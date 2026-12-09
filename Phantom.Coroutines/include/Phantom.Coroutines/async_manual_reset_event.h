#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_MANUAL_RESET_EVENT_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_MANUAL_RESET_EVENT_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <atomic>
#include <type_traits>
#include "policies.h"
#include "detail/atomic_state.h"
#include "detail/coroutine.h"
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
struct async_manual_reset_event_policy : Policies::policy
{
    Cancellation cancellation;
    Cardinality awaiter_cardinality;
    Continuation continuation_type;
    AwaitResultOnDestruction await_result_on_destruction;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_manual_reset_event_policy
        {
            .cancellation = cancellation + other.cancellation,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .continuation_type = continuation_type + other.continuation_type,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
        };
    }

    friend constexpr bool operator==(
        const async_manual_reset_event_policy& lhs,
        const async_manual_reset_event_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_manual_reset_event_policy =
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
constexpr is_async_manual_reset_event_policy auto default_async_manual_reset_event_policy = async_manual_reset_event_policy
{
    .cancellation = await_is_not_cancellable{},
    .awaiter_cardinality = multiple_awaiters{},
    .continuation_type = default_continuation_type{},
    .await_result_on_destruction = noop_on_destroy{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto Policy = Policies::unspecified{}
> class async_manual_reset_event : Policies::policy_consumer
{
public:
    static constexpr is_async_manual_reset_event_policy auto policy = default_async_manual_reset_event_policy + Policy;
    using continuation_type = policy_type_t<policy.continuation_type>;

private:
    class awaiter;
    struct SignalledState {};
    struct WaitingCoroutineState {};

    class awaiter
    {
        friend class async_manual_reset_event;

        union
        {
            awaiter* m_nextAwaiter;
            async_manual_reset_event* m_event;
        };

        coroutine_handle<> m_continuation;

        awaiter(
            async_manual_reset_event* event
        ) :
            m_event{ event }
        {}

    public:
        bool await_ready() const noexcept
        {
            // We can do a simple load to enable continuing manual reset
            // events in await_ready without having to do any exchange operations.
            return m_event->m_state.load(std::memory_order_acquire) == SignalledState{};
        }

        bool await_suspend(
            coroutine_handle<> continuation
        ) noexcept
        {
            auto nextStateLambda = [&](auto previousState) -> state_type
            {
                if (previousState == SignalledState{})
                {
                    return SignalledState{};
                }

                m_nextAwaiter = previousState.template as<WaitingCoroutineState>();
                m_continuation = continuation;
                return this;
            };

            auto previousState = detail::compare_exchange_weak_loop(
                m_event->m_state,
                nextStateLambda,
                std::memory_order_relaxed,
                std::memory_order_release,
                std::memory_order_acquire
            );

            return previousState != SignalledState{};
        }

        void await_resume() const noexcept
        {
        }
    };


    typedef atomic_state<
        SingletonState<SignalledState>,
        StateSet<WaitingCoroutineState, awaiter*>
    > atomic_state_type;
    typedef state<atomic_state_type> state_type;
    static inline const state_type NotSignalledState = state_type{ nullptr };

    atomic_state_type m_state;

public:
    async_manual_reset_event(
        bool isSignalled = false
        ) noexcept
        :
        m_state{ isSignalled ? state_type{SignalledState{}} : NotSignalledState }
    {
    }

    bool is_set() const noexcept
    {
        return m_state.load(std::memory_order_acquire) == SignalledState{};
    }

    void set() noexcept
    {
        auto previousState = m_state.exchange(SignalledState{});
        if (previousState.template is<SignalledState>())
        {
            return;
        }
        auto signalledAwaiter = previousState.template as<WaitingCoroutineState>();
        while (signalledAwaiter)
        {
            auto nextAwaiter = signalledAwaiter->m_nextAwaiter;
            signalledAwaiter->m_continuation.resume();
            signalledAwaiter = nextAwaiter;
        }
    }

    void reset() noexcept
    {
        state_type signalled = SignalledState{};

        // If the state is signalled, sets it to not signalled.
        // If the state is not signalled, stays not signalled.
        // If the state is that there is a waiter (and therefore not signalled), stays with a waiter.
        m_state.compare_exchange_strong(
            signalled,
            NotSignalledState);
    }

    awaiter operator co_await() const noexcept
    {
        return awaiter{ const_cast<async_manual_reset_event*>(this) };
    }
};

} // namespace Phantom::Coroutines
#endif
