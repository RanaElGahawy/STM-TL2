/**
 * @file   tm.cpp
 * @author Rana ElGahawy
 *
 * @section DESCRIPTION
 *
 * Implementation of Transactional Locking memory (TL2)
 * according to the paper Transaction Locking II
 *
 **/

#include <atomic>
#include <cstring>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <mutex>
#include <algorithm>

#include "tm.hpp"
#include "macros.h"

using namespace std;

struct VerionedWriteLocks
{
    atomic<uintptr_t> lock{0};

    static constexpr uintptr_t lock_bit = 1;
    static constexpr uintptr_t mask = ~lock_bit;

    bool is_locked() const
    {
        return (lock.load(memory_order_relaxed) & lock_bit);
    }

    uintptr_t get_lock_version() const
    {
        return (lock.load(memory_order_relaxed) >> 1);
    }

    bool get_lock()
    {
        uintptr_t curr = lock.load(memory_order_relaxed);
        if (curr & lock_bit)
            return false;
        return lock.compare_exchange_strong(curr, curr | lock_bit, memory_order_acquire, memory_order_relaxed);
    }

    void unlock(uintptr_t v)
    {
        lock.store((v << 1), memory_order_release);
    }

    void keep_version()
    {
        lock.fetch_and(mask, memory_order_release);
    }
};

struct Read
{
    VerionedWriteLocks *lock;
};

struct Write
{
    VerionedWriteLocks *lock;
    void *addr;
    vector<uint8_t> value;
};

struct Trasaction
{
    uintptr_t rv;
    uintptr_t wv;
    bool is_ro;
    vector<Read> read_set;
    vector<Write> write_set;

    unordered_map<void *, size_t> prev_writes;
    unordered_set<void *> allocated_segments;
    unordered_set<void *> segments_to_free;
};

struct Region
{
    void *start;
    size_t size;
    size_t align;

    atomic<uintptr_t> global_clock{0};

    static constexpr size_t stripe = 1 << 10;
    VerionedWriteLocks *locks;

    mutex alloc_mutex;
    unordered_set<void *> allocated_segments;

    VerionedWriteLocks *get_lock(void const *addr)
    {
        uintptr_t hash = (((uintptr_t)addr >> 2) & (stripe - 1));
        return &locks[hash];
    }
};

/** Create (i.e. allocate + init) a new shared memory region, with one first non-free-able allocated segment of the requested size and alignment.
 * @param size  Size of the first shared segment of memory to allocate (in bytes), must be a positive multiple of the alignment
 * @param align Alignment (in bytes, must be a power of 2) that the shared memory region must support
 * @return Opaque shared memory region handle, 'invalid_shared' on failure
 **/
shared_t tm_create(size_t size, size_t align) noexcept
{
    if (unlikely(size == 0 || align == 0 || (align & (align - 1)) != 0 || size % align != 0))
    {
        return invalid_shared;
    }

    Region *region = new Region;
    region->start = aligned_alloc(align, size);
    if (unlikely(!region->start))
    {
        delete region;
        return invalid_shared;
    }

    memset(region->start, 0, size);

    region->size = size;
    region->align = align;

    region->locks = new VerionedWriteLocks[region->stripe];
    if (unlikely(!region->locks))
    {
        free(region->start);
        delete region;
        return invalid_shared;
    }

    return (shared_t)(region);
}

/** Destroy (i.e. clean-up + free) a given shared memory region.
 * @param shared Shared memory region to destroy, with no running transaction
 **/
void tm_destroy(shared_t shared) noexcept
{
    Region *region = (Region *)(shared);

    if (unlikely(!region))
        return;

    for (void *segment : region->allocated_segments)
    {
        free(segment);
    }

    free(region->start);
    delete[] region->locks;
    delete region;
}

/** [thread-safe] Return the start address of the first allocated segment in the shared memory region.
 * @param shared Shared memory region to query
 * @return Start address of the first allocated segment
 **/
void *tm_start(shared_t shared) noexcept
{
    Region *region = (Region *)(shared);
    return region->start;
}

/** [thread-safe] Return the size (in bytes) of the first allocated segment of the shared memory region.
 * @param shared Shared memory region to query
 * @return First allocated segment size
 **/
size_t tm_size(shared_t shared) noexcept
{
    Region *region = (Region *)(shared);
    return region->size;
}

/** [thread-safe] Return the alignment (in bytes) of the memory accesses on the given shared memory region.
 * @param shared Shared memory region to query
 * @return Alignment used globally
 **/
size_t tm_align(shared_t shared) noexcept
{
    Region *region = (Region *)(shared);
    return region->align;
}

/** [thread-safe] Begin a new transaction on the given shared memory region.
 * @param shared Shared memory region to start a transaction on
 * @param is_ro  Whether the transaction is read-only
 * @return Opaque transaction ID, 'invalid_tx' on failure
 **/
tx_t tm_begin(shared_t shared, bool is_ro) noexcept
{
    Region *region = (Region *)(shared);

    if (unlikely(!region))
        return invalid_tx;

    Trasaction *tx = new Trasaction;

    if (unlikely(!tx))
        return invalid_tx;

    tx->is_ro = is_ro;
    tx->rv = region->global_clock.load(memory_order_relaxed);

    return (tx_t)(tx);
}

/** [thread-safe] End the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to end
 * @return Whether the whole transaction committed
 **/
bool tm_end(shared_t shared, tx_t tx) noexcept
{
    Region *region = (Region *)(shared);
    Trasaction *txn = (Trasaction *)(tx);

    if (unlikely(!region || !txn))
    {
        return false;
    }

    if (txn->is_ro || txn->write_set.empty())
    {
        for (void *seg : txn->segments_to_free)
        {
            {
                lock_guard<mutex> guard(region->alloc_mutex);
                region->allocated_segments.erase(seg);
            }
            free(seg);
        }

        delete txn;
        return true;
    }

    vector<VerionedWriteLocks *> locks;

    for (auto &w : txn->write_set)
    {
        auto lock = w.lock;
        if (find(locks.begin(), locks.end(), lock) == locks.end())
            locks.push_back(lock);
    }

    size_t locked_count = 0;
    sort(locks.begin(), locks.end());

    for (auto *lock : locks)
    {
        uintptr_t v = lock->get_lock_version();

        if (lock->is_locked() || v > txn->rv || !lock->get_lock())
        {
            // unlock all the acquired locks in case of failure to commit
            for (size_t i = 0; i < locked_count; ++i)
            {
                locks[i]->keep_version();
            }

            // free all the allocated segment in that transaction
            for (void *seg : txn->allocated_segments)
            {
                {
                    lock_guard<mutex> guard(region->alloc_mutex);
                    region->allocated_segments.erase(seg);
                }
                free(seg);
            }

            delete txn;
            return false;
        }
        locked_count++;
    }

    txn->wv = region->global_clock.fetch_add(1, memory_order_acq_rel) + 1;

    // skip if no other trascation commited
    if (txn->rv + 1 != txn->wv)
    {
        for (auto &r : txn->read_set)
        {
            if (r.lock->is_locked() || r.lock->get_lock_version() > txn->rv)
            {
                // unlock all the acquired locks in case of failure to commit
                for (size_t i = 0; i < locked_count; ++i)
                {
                    locks[i]->keep_version();
                }

                // free all the allocated segment in that transaction
                for (void *seg : txn->allocated_segments)
                {
                    {
                        lock_guard<mutex> guard(region->alloc_mutex);
                        region->allocated_segments.erase(seg);
                    }
                    free(seg);
                }
                delete txn;
                return false;
            }
        }
    }

    // Commit
    for (auto &w : txn->write_set)
    {
        memcpy(w.addr, w.value.data(), w.value.size());
    }

    for (void *seg : txn->segments_to_free)
    {
        {
            lock_guard<mutex> guard(region->alloc_mutex);
            region->allocated_segments.erase(seg);
        }
        free(seg);
    }

    // unlock and update version to wv
    for (auto *lock : locks)
    {
        lock->unlock(txn->wv);
    }

    delete txn;
    return true;
}

/** [thread-safe] Read operation in the given transaction, source in the shared region and target in a private region.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param source Source start address (in the shared region)
 * @param size   Length to copy (in bytes), must be a positive multiple of the alignment
 * @param target Target start address (in a private region)
 * @return Whether the whole transaction can continue
 **/
bool tm_read(shared_t shared, tx_t tx, void const *source, size_t size, void *target) noexcept
{
    Region *region = (Region *)(shared);
    Trasaction *txn = (Trasaction *)(tx);

    if (unlikely(!region || !txn))
    {
        return false;
    }

    const uint8_t *src = (const uint8_t *)(source);
    uint8_t *tar = (uint8_t *)(target);
    size_t align = region->align;

    for (size_t i = 0; i < size; i += align)
    {
        void const *addr = src + i;

        // read from buffered writes if already modified in this trasaction
        auto it = txn->prev_writes.find((void *)addr);
        if (it != txn->prev_writes.end())
        {
            memcpy(tar + i, txn->write_set[it->second].value.data(), align);
            continue;
        }

        VerionedWriteLocks *lock = region->get_lock(addr);
        uintptr_t v1 = lock->get_lock_version();
        if (lock->is_locked() || v1 > txn->rv)
            return false;

        memcpy(tar + i, addr, align);

        uintptr_t v2 = lock->get_lock_version();
        if (v1 != v2)
            return false;

        if (!txn->is_ro)
            txn->read_set.push_back({lock});
    }

    return true;
}

/** [thread-safe] Write operation in the given transaction, source in a private region and target in the shared region.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param source Source start address (in a private region)
 * @param size   Length to copy (in bytes), must be a positive multiple of the alignment
 * @param target Target start address (in the shared region)
 * @return Whether the whole transaction can continue
 **/
bool tm_write(shared_t shared, tx_t tx, void const *source, size_t size, void *target) noexcept
{
    Region *region = (Region *)(shared);
    Trasaction *txn = (Trasaction *)(tx);

    if (unlikely(!region || !txn))
    {
        return false;
    }

    const uint8_t *src = (const uint8_t *)(source);
    uint8_t *tar = (uint8_t *)(target);
    size_t align = region->align;

    for (size_t i = 0; i < size; i += align)
    {
        void *addr = tar + i;

        auto it = txn->prev_writes.find((void *)addr);
        if (it != txn->prev_writes.end())
        {
            memcpy(txn->write_set[it->second].value.data(), src + i, align);
        }
        else
        {
            Write w;
            w.addr = addr;
            w.value.resize(align);
            memcpy(w.value.data(), src + i, align);
            w.lock = region->get_lock(addr);

            // store its index in the write set to get back incase of a read
            txn->prev_writes[addr] = txn->write_set.size();
            txn->write_set.push_back(move(w));
        }
    }

    return true;
}

/** [thread-safe] Memory allocation in the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param size   Allocation requested size (in bytes), must be a positive multiple of the alignment
 * @param target Pointer in private memory receiving the address of the first byte of the newly allocated, aligned segment
 * @return Whether the whole transaction can continue (success/nomem), or not (abort_alloc)
 **/
Alloc tm_alloc(shared_t shared, tx_t tx, size_t size, void **target) noexcept
{
    Region *region = (Region *)(shared);
    Trasaction *txn = (Trasaction *)(tx);

    if (unlikely(!region || !txn || !target || size % region->align != 0))
    {
        return Alloc::abort;
    }

    void *segment = aligned_alloc(region->align, size);

    if (!segment)
    {
        return Alloc::nomem;
    }

    memset(segment, 0, size);

    {
        lock_guard<mutex> guard(region->alloc_mutex);
        region->allocated_segments.insert(segment);
    }

    txn->allocated_segments.insert(segment);
    *target = segment;

    return Alloc::success;
}

/** [thread-safe] Memory freeing in the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param target Address of the first byte of the previously allocated segment to deallocate
 * @return Whether the whole transaction can continue
 **/
bool tm_free(shared_t shared, tx_t tx, void *target) noexcept
{
    Region *region = (Region *)(shared);
    Trasaction *txn = (Trasaction *)(tx);

    if (unlikely(!region || !txn || !target))
    {
        return false;
    }

    txn->segments_to_free.insert(target);
    return true;
}