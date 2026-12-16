#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_SEQUENCE_BARRIER_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_SEQUENCE_BARRIER_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <assert.h>
#include <atomic>
#include <concepts>
#include <functional>
#include <limits>
#include "detail/config_macros.h"
#include "detail/atomic_state.h"
#include "detail/coroutine.h"
#include "detail/fibonacci_heap.h"
#include "detail/immovable_object.h"
#include "policies.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Cancellation = Policies::unspecified,
    typename Continuation = Policies::unspecified,
    typename Cardinality = Policies::unspecified,
    typename AwaitResultOnDestruction = Policies::unspecified
>
struct async_sequence_barrier_policy : Policies::policy
{
    Cancellation cancellation;
    Continuation continuation_type;
    Cardinality awaiter_cardinality;
    AwaitResultOnDestruction await_result_on_destruction;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_sequence_barrier_policy
        {
            .cancellation = cancellation + other.cancellation,
            .continuation_type = continuation_type + other.continuation_type,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
        };
    }

    friend constexpr bool operator==(
        const async_sequence_barrier_policy& lhs,
        const async_sequence_barrier_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Policy
> concept is_async_sequence_barrier_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& is_awaiter_cardinality_policy<decltype(Policy::awaiter_cardinality)>
&& (
    is_concrete_policy<decltype(Policy::await_result_on_destruction), noop_on_destroy>
    || is_concrete_policy<decltype(Policy::await_result_on_destruction), fail_on_destroy_with_awaiters>
);

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_sequence_barrier_policy auto default_async_sequence_barrier_policy = async_sequence_barrier_policy
{
    .cancellation = await_is_not_cancellable{},
    .continuation_type = default_continuation_type{},
    .awaiter_cardinality = multiple_awaiters{},
    .await_result_on_destruction = noop_on_destroy{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Value = std::size_t,
    typename Comparer = std::less<Value>,
    auto Policy = Policies::unspecified{}
> class async_sequence_barrier
    :
    private Policies::policy_consumer,
    private detail::immovable_object
{
public:
    static constexpr is_async_sequence_barrier_policy auto policy = default_async_sequence_barrier_policy + Policy;
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;
    using value_type = Value;
private:
    using atomic_value_type = std::atomic<value_type>;

    class awaiter;
    struct awaiter_heap_builder;

    static constexpr std::size_t maximumAwaiterDegree = std::numeric_limits<std::size_t>::digits;
    typedef std::size_t degree_type;

    bool is_published(
        Value lowestUnpublishedValue,
        Value valueToCheck
    )
    {
        return !m_heapBuilder.m_comparer(
            lowestUnpublishedValue,
            valueToCheck
        );
    }

    class awaiter
    {
        friend class async_sequence_barrier;

        value_type m_lowestUnpublishedValue;

        async_sequence_barrier* m_sequenceBarrier;
        awaiter* m_siblingPointer;
        awaiter* m_subtreePointer = nullptr;
        degree_type m_degree = 0;
        continuation_type m_continuation;

        // We atomically decrement this to resume the awaiter.
        // When the value reaches zero, we should be resumed.
        std::atomic<int> m_resumeCount = 2;

        awaiter(
            async_sequence_barrier* sequenceBarrier,
            value_type lowestUnpublishedValue
        ) :
            m_sequenceBarrier{ sequenceBarrier },
            m_lowestUnpublishedValue{ lowestUnpublishedValue }
        {}

    public:
        bool await_ready() noexcept
        {
            auto lowestUnpublishedValue = m_sequenceBarrier->m_lowestUnpublishedValue.load(
                std::memory_order_acquire
            );

            if (m_sequenceBarrier->is_published(
                lowestUnpublishedValue,
                m_lowestUnpublishedValue))
            {
                m_lowestUnpublishedValue = lowestUnpublishedValue;
                return true;
            }

            return false;
        }

        bool await_suspend(
            auto continuation
        ) noexcept
        {
            m_continuation = continuation;

            auto requestedLowestUnpublishedValue = m_lowestUnpublishedValue;

            // Enqueue this awaiter into the linked list of awaiters.
            auto nextQueuedAwaiter = m_sequenceBarrier->async_sequence_barrier::m_queuedAwaiters.load(
                std::memory_order_relaxed
            );

            do
            {
                m_siblingPointer = nextQueuedAwaiter;
            } while (!m_sequenceBarrier->async_sequence_barrier::m_queuedAwaiters.compare_exchange_weak(
                nextQueuedAwaiter,
                this,
                std::memory_order_acq_rel,
                std::memory_order_relaxed
            ));

            // It's possible that some thread has now published a value that would cause us to resume.
            auto actualLowestUnpublishedValue = m_sequenceBarrier->m_lowestUnpublishedValue.load(
                std::memory_order_acquire
            );

            if (m_sequenceBarrier->is_published(
                actualLowestUnpublishedValue,
                requestedLowestUnpublishedValue))
            {
                m_sequenceBarrier->resume_awaiters(
                    actualLowestUnpublishedValue
                );
            }

            // When we reach here, we might need to resume if we're the last one to decrement
            // m_resumeCount.
            if (m_resumeCount.fetch_sub(
                    1,
                    std::memory_order_acquire
                ) == 1)
            {
                // We're the last one to decrement m_resumeCount, so we should resume.
                return false;
            }

            return true;
        }

        value_type await_resume() noexcept
        {
            return m_lowestUnpublishedValue - 1;
        }
    };

    struct awaiter_heap_builder
        :
        public detail::fibonacci_heap_builder<awaiter*>
    {
        Comparer m_comparer;

        bool precedes(
            awaiter* left,
            awaiter* right
        )
        {
            return m_comparer(
                left->m_lowestUnpublishedValue,
                right->m_lowestUnpublishedValue);
        }

        static bool is_empty(
            awaiter* heap
        ) {
            return !heap;
        }

        static awaiter* empty()
        {
            return nullptr;
        }

        static awaiter** child(
            awaiter* heap)
        {
            return &heap->m_subtreePointer;
        }

        static awaiter** sibling(
            awaiter* heap)
        {
            return &heap->m_siblingPointer;
        }

        static std::size_t& degree(
            awaiter* heap)
        {
            return heap->m_degree;
        }
    };

    void resume_awaiters(
        this auto& self,
        value_type& lowestUnpublishedValue
    )
    {
        awaiter* awaitersToResume = nullptr;

        // Take ownership of the enqueued awaiters.
        // We only need to do this once, since any new queued awaiter after this step
        // that would need to be resumed will itself do this sequence on its thread.
        awaiter* newAwaitersHeap = self.async_sequence_barrier::m_queuedAwaiters.exchange(
            nullptr,
            std::memory_order_acquire
        );

        while (true)
        {
            auto previousLowestUnpublishedValue = lowestUnpublishedValue;

            // Take ownership of the awaiters heap
            auto oldAwaitersHeap = self.async_sequence_barrier::m_awaitersHeap.exchange(
                nullptr,
                std::memory_order_acquire
            );

            assert(self.async_sequence_barrier::m_heapBuilder.is_canonical(
                oldAwaitersHeap));

            auto predicate = self.async_sequence_barrier::m_heapBuilder.collect_predicate(
                &awaitersToResume,
                [&](awaiter* heap)
                {
                    return self.async_sequence_barrier::is_published(
                        lowestUnpublishedValue,
                        heap->m_lowestUnpublishedValue
                    );
                });

            auto heapsToExtract = {
                oldAwaitersHeap,
                newAwaitersHeap
            };

            newAwaitersHeap = self.async_sequence_barrier::m_heapBuilder.extract(
                std::move(predicate),
                std::move(heapsToExtract));

            assert(self.async_sequence_barrier::m_heapBuilder.is_canonical(
                newAwaitersHeap));

            // Put back the heap if we can
            oldAwaitersHeap = nullptr;
            if (newAwaitersHeap != nullptr
                &&
                !self.async_sequence_barrier::m_awaitersHeap.compare_exchange_strong(
                    oldAwaitersHeap,
                    newAwaitersHeap,
                    // We need acquire so that if we read any awaiters, we read any published value.
                    // We need release so that if we write the awaiters back, all threads can see the updated heap structure
                    std::memory_order_acq_rel,
                    std::memory_order_acquire))
            {
                // If we couldn't put the heap back,
                // then there's another heap that we might
                // need to trigger the awaiters of.
                // We'll pull it and ask it.
                continue;
            }

            // We've put back the new awaiter heap,
            // any future awaiters we service should come
            // from only the oldAwaitersHeap.
            newAwaitersHeap = nullptr;

            // Since we put back the heap, the current published value
            // may have changed while we had sole ownership of the heap.
            // If so, we might have put back heap
            // entries that are already resumable, so we have to go
            // through them again to see what is resumable.
            // We do the load now so that we don't stay in the loop
            // in case we have waiters to resume and that resumption
            // causes this thread to wait a long time.
            lowestUnpublishedValue = self.async_sequence_barrier::m_lowestUnpublishedValue.load(
                std::memory_order_acquire
            );

            // Resume the resumable awaiters.  
            // We do this here so that we don't hold onto a list of awaiters
            // indefinitely while we resume some of them.
            // In other words, some other thread is free to resume the awaiters
            // we've put back onto the heap while we resume this list.
            while (awaitersToResume)
            {
                // resuming the awaiter might destroy it, so we collect the sibling pointer first.
                auto nextAwaiter = awaitersToResume->m_siblingPointer;
                if (awaitersToResume->m_resumeCount.fetch_sub(
                        1,
                        std::memory_order_acquire
                    ) == 1)
                {
                    // We're the last one to decrement m_resumeCount, so we should resume it.
                    awaitersToResume->m_continuation.resume();
                }
                awaitersToResume = nextAwaiter;
            }

            // Now check to see whether any of the awaiters we might have
            // put back are possibly resumable.  If they are, then
            // try the loop again.
            if (lowestUnpublishedValue == previousLowestUnpublishedValue)
            {
                break;
            }
        }

    }

public:
    explicit async_sequence_barrier(
        value_type initialPublishedValue = -1,
        Comparer comparer = {}
    ) noexcept :
        m_lowestUnpublishedValue{ initialPublishedValue + 1 },
        m_heapBuilder
        {
            .m_comparer = { std::move(comparer) },
        }
    {}

    std::size_t publish(
        this auto& self,
        value_type value
    ) noexcept
    {
        auto nextLowestUnpublishedValue = value + 1;
        
        auto currentLowestUnpublishedValue = self.m_lowestUnpublishedValue.load(
            std::memory_order_acquire);

        do
        {
            if (nextLowestUnpublishedValue <= currentLowestUnpublishedValue)
            {
                return currentLowestUnpublishedValue - 1;
            }
        } while (!self.m_lowestUnpublishedValue.compare_exchange_strong(
            currentLowestUnpublishedValue,
            nextLowestUnpublishedValue,
            std::memory_order_acq_rel,
            std::memory_order_acquire
        ));

        self.async_sequence_barrier::resume_awaiters(
            nextLowestUnpublishedValue
        );

        return nextLowestUnpublishedValue - 1;
    }

    awaiter wait_until_published(
        this auto& self,
        value_type value
    ) noexcept
    {
        return awaiter{ &self, value + 1 };
    }

    auto last_published() const noexcept
    {
        return m_lowestUnpublishedValue.load(
            std::memory_order_acquire
        ) - 1;
    }

private:
    atomic_value_type m_lowestUnpublishedValue;
    std::atomic<awaiter*> m_queuedAwaiters;
    std::atomic<awaiter*> m_awaitersHeap;
    awaiter_heap_builder m_heapBuilder;

};
} // namespace Phantom::Coroutines
#endif
