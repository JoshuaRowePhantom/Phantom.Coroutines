#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_AUTO_RESET_EVENT_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_AUTO_RESET_EVENT_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <algorithm>
#include <atomic>
#include "detail/config_macros.h"
#include "detail/coroutine.h"
#include "double_wide_atomic.h"
#include "policies.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Cancellation = Policies::unspecified,
    typename Cardinality = Policies::unspecified,
    typename Continuation = Policies::unspecified,
    typename AwaitResultOnDestruction = Policies::unspecified
>
struct async_auto_reset_event_policy : Policies::policy
{
    Cancellation cancellation;
    Cardinality awaiter_cardinality;
    Continuation continuation_type;
    AwaitResultOnDestruction await_result_on_destruction;


    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_auto_reset_event_policy
        {
            .cancellation = cancellation + other.cancellation,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .continuation_type = continuation_type + other.continuation_type,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
        };
    }

    friend constexpr bool operator==(
        const async_auto_reset_event_policy& lhs,
        const async_auto_reset_event_policy& rhs
        ) = default;
};


PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_auto_reset_event_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
// Technically, we have no special support for single awaiters yet,
// but the user-visible functionality is identical to multi awaiters.
&& is_awaiter_cardinality_policy<decltype(Policy::awaiter_cardinality)>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& (
    // Technically, we have no special support for failing on destroy with awaiters yet,
    // but the user-visible functionality is identical to noop in release builds.
    is_concrete_policy<decltype(Policy::await_result_on_destruction), noop_on_destroy>
    || is_concrete_policy<decltype(Policy::await_result_on_destruction), fail_on_destroy_with_awaiters>
);
PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_auto_reset_event_policy auto default_async_auto_reset_event_policy = async_auto_reset_event_policy
{
    .cancellation = await_is_not_cancellable{},
    .awaiter_cardinality = multiple_awaiters{},
    .continuation_type = default_continuation_type{},
    .await_result_on_destruction = noop_on_destroy{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto Policy = Policies::unspecified{}
> class async_auto_reset_event : Policies::policy_consumer
{
public:
    static constexpr is_async_auto_reset_event_policy auto policy = default_async_auto_reset_event_policy + Policy;
    using continuation_type = policy_type_t<policy.continuation_type>;

private:
    struct state_type
    {
        std::size_t m_waitingCount = 0;
        std::size_t m_setCount = 0;
    };

    class awaiter;

    // Awaiters that have been pulled from the m_state variable
    // and that should be resumed before those in the m_state variable.
    double_wide_atomic<double_wide_value<state_type>> m_state;
    std::atomic<awaiter*> m_pendingAwaiters = nullptr;
    awaiter* m_unservicedAwaiters = nullptr;
    awaiter** m_unservicedAwaitersTail = &m_unservicedAwaiters;

    void resume_awaiters(
        double_wide_value<state_type> previousState
    )
    {
        std::size_t fetchCount = 1;
        awaiter* waitersToService = nullptr;
        awaiter** waitersToServiceTail = &waitersToService;

        /*

Resume_FetchListenersToService:
    while FetchingCount # 0 do
        assert ~Destroyed;
*/
        while (fetchCount)
        {
            /*
        \* This requires a single atomic exchange of EnqueuedListeners
        FetchedListeners := EnqueuedListeners;
        EnqueuedListeners := << >>;

        */
            auto fetchedWaiters = m_pendingAwaiters.exchange(
                nullptr,
                std::memory_order_acquire);

            /*
Resume_DecrementCounts_and_AdjustLists:
        assert ~Destroyed;
        ListenersToService := ListenersToService \o
            SubSeq(
                UnservicedListeners \o FetchedListeners,
                1,
                FetchingCount)
        ||
        UnservicedListeners := SubSeq(
            UnservicedListeners \o FetchedListeners,
            FetchingCount + 1,
            Len(UnservicedListeners \o FetchedListeners));

        FetchedListeners := << >>;
        */

            // It's possible that fetchedWaiters is null
            // if a waiter added itself to m_pendingAwaiters
            // but hadn't yet increased the count,
            // the waiter is fetched by a previous instance of the loop,
            // and then the waiter increments the count and this loop
            // reaches here again.
            if (fetchedWaiters)
            {
                // fetchedWaiters is in reverse order of delivery,
                // so reverse it and append to m_unservicedAwaiters
                awaiter* unservicedAwaiters = nullptr;
                // The first item in fetchedAwaiters will end up being the last in
                // concatenated list, so record its next pointer as the new tail.
                auto newTail = &fetchedWaiters->m_nextAwaiter;
                while (fetchedWaiters)
                {
                    auto next = fetchedWaiters->m_nextAwaiter;
                    fetchedWaiters->m_nextAwaiter = unservicedAwaiters;
                    unservicedAwaiters = fetchedWaiters;
                    *m_unservicedAwaitersTail = fetchedWaiters;
                    fetchedWaiters = next;
                }
                m_unservicedAwaitersTail = newTail;
            }

            // Now iterate forward through m_unservicedAwaiters
            // to move fetchCount items to our local set to service.

            // This concatenates the lists.
            *waitersToServiceTail = m_unservicedAwaiters;

            for (std::size_t counter = 0; counter < fetchCount; ++counter)
            {
                waitersToServiceTail = &m_unservicedAwaiters->m_nextAwaiter;
                m_unservicedAwaiters = m_unservicedAwaiters->m_nextAwaiter;
                if (m_unservicedAwaiters == nullptr)
                {
                    m_unservicedAwaitersTail = &m_unservicedAwaiters;
                }
            }
            *waitersToServiceTail = nullptr;

            /*
        */
        /*
        \* This requires an atomic read modify write of SetCount + WaiterCount
        \* simultaneously.
        SetCount := SetCount - FetchingCount;
        WaiterCount := WaiterCount - FetchingCount;
        FetchingCount := Min({ SetCount, WaiterCount });
        */
            double_wide_value<state_type> nextState;
            do
            {
                nextState = previousState;
                nextState->m_setCount -= fetchCount;
                nextState->m_waitingCount -= fetchCount;
            } while (!m_state.compare_exchange_weak(
                previousState,
                nextState));

            fetchCount = std::min(
                nextState->m_setCount,
                nextState->m_waitingCount);
        /*
    end while;
    */
        }
        /*
Resume_SignalListeners:
    while ListenersToService # << >> do
        ListenerStates[Head(ListenersToService)] := "Complete";
        ListenersToService := Tail(ListenersToService);
    end while;
    return;
end procedure;
        */
        
        // Now all the pending awaiters are in waitersToService
        while (waitersToService)
        {
            auto next = waitersToService->m_nextAwaiter;
            if (waitersToService->m_referenceCount.fetch_sub(1, std::memory_order_acquire) == 1)
            {
                waitersToService->m_continuation.resume();
            }
            waitersToService = next;
        }
    }

    // This class follows the algorithm in AutoResetEvent_v2.tla
    class awaiter
    {
        friend class async_auto_reset_event;

        union
        {
            awaiter* m_nextAwaiter;
            async_auto_reset_event* m_event;
        };

        continuation_type m_continuation;
        std::atomic<char> m_referenceCount = 2;

        awaiter(
            async_auto_reset_event* event
        ) :
            m_event{ event }
        {}

    public:
        bool await_ready() const noexcept
        {

            /*
        \* This requires an atomic read modify write of SetCount + WaiterCount
        \* simultaneously.
        await SetCount > WaiterCount;
        SetCount := SetCount - 1;
        ListenerStates[self] := "Complete";
            */
            double_wide_value previousState = m_event->m_state.load_inconsistent();

            // Try once to resume with a single compare-exchange.
            auto nextState = previousState;

            if (nextState->m_setCount > nextState->m_waitingCount)
            {
                nextState->m_setCount--;
                return m_event->m_state.compare_exchange_weak(
                    previousState,
                    nextState);
            }

            return false;
        }
        
        bool
            await_suspend(
                continuation_type continuation
        ) noexcept
        {
            // We replace m_event with an awaiter pointer in this method,
            // so hold onto event locally.
            auto event = m_event;


            // Try once to resume with a single compare-exchange.

            // If that didn't work, add ourselves to the pending awaiters
            // list and then try resuming pending awaiters.

            /*

Listen_EnqueueWaiter:
        EnqueuedListeners := EnqueuedListeners \o << self >>;
        ListenerStates[self] := "Waiting";
*/
            m_continuation = continuation;
            m_nextAwaiter = event->m_pendingAwaiters.load(
                std::memory_order_relaxed);
            while (!event->m_pendingAwaiters.compare_exchange_weak(
                m_nextAwaiter,
                this,
                std::memory_order_acq_rel
            ))
            {
            }

/*
Listen_IncrementWaiterCount:
        \* This requires an atomic read modify write of SetCount + WaiterCount
        \* simultaneously.
        WaiterCount := WaiterCount + 1;
        if SetCount > 0 /\ WaiterCount = 1 then
            call ResumeAwaiters(
                Min({ SetCount, WaiterCount }));
        end if;
            */
            double_wide_value previousState = event->m_state.load_inconsistent();
            double_wide_value nextState = previousState;
            do
            {
                nextState->m_setCount = previousState->m_setCount;
                nextState->m_waitingCount = previousState->m_waitingCount + 1;
            } while (!event->m_state.compare_exchange_weak(
                previousState,
                nextState));

            if (nextState->m_setCount != 0
                && nextState->m_waitingCount == 1)
            {
                event->resume_awaiters(
                    nextState);
            }

            if (m_referenceCount.fetch_sub(1, std::memory_order_acquire) == 1)
            {
                return false;
            }

            return true;
        }

        void await_resume(
        ) const noexcept
        {
        }
    };

public:
    async_auto_reset_event(
        bool isSignalled = false
        )
        :
        m_state
        { {
            .m_waitingCount = 0,
            .m_setCount = isSignalled ? std::size_t(1) : std::size_t(0),
        } }
    {
    }

    bool is_set() const noexcept
    {
        auto state = m_state.load();
        return state->m_setCount > state->m_waitingCount;
    }

    void set() noexcept
    {
        /*

        \* Set is a noop when SetCount >= WaiterCount + 1
        \* This action requires an atomic read modify write of SetCount + WaiterCount
        \* simultaneously.
        await SetCount < WaiterCount + 1;
        SetCount := Min({SetCount + 1, WaiterCount + 1});
        if SetCount = 1 /\ WaiterCount > 0 then
            call ResumeAwaiters(
                Min({ SetCount, WaiterCount }));
            goto Set;
        end if;

        */
        double_wide_value<state_type> previousState = m_state.load_inconsistent();
        double_wide_value<state_type> nextState;
        do
        {
            nextState = previousState;
            nextState->m_setCount = std::min(
                nextState->m_setCount + 1, 
                nextState->m_waitingCount + 1);
        } while (!m_state.compare_exchange_weak(
            previousState, 
            nextState));

        if (nextState->m_setCount == 1
            && nextState->m_waitingCount != 0)
        {
            resume_awaiters(
                nextState);
        }
    }

    void reset() noexcept
    {
        /*
            await SetCount > WaiterCount;
            SetCount := SetCount - 1;
        */

        double_wide_value<state_type> previousState = m_state.load_inconsistent();
        double_wide_value<state_type> nextState;
        do
        {
            nextState = previousState;
            if (nextState->m_setCount > nextState->m_waitingCount)
            {
                nextState->m_setCount--;
            }
        } while (!m_state.compare_exchange_weak(
            previousState,
            nextState));
    }

    awaiter operator co_await() const noexcept
    {
        return awaiter{ const_cast<async_auto_reset_event*>(this) };
    }
};

} // namespace Phantom::Coroutines
#endif
