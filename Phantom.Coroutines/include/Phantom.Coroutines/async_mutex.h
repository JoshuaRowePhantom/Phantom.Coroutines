#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_MUTEX_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_MUTEX_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <concepts>
#include "detail/config_macros.h"
#include "detail/atomic_state.h"
#include "detail/coroutine.h"
#include "detail/immovable_object.h"
#include "detail/non_copyable.h"
#include "awaiter_list.h"
#include <type_traits>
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
    typename AwaitResultOnDestruction = Policies::unspecified,
    typename Ordering = Policies::unspecified
>
struct async_mutex_policy : Policies::policy
{
    Cancellation cancellation;
    Cardinality awaiter_cardinality;
    Continuation continuation_type;
    AwaitResultOnDestruction await_result_on_destruction;
    Ordering ordering;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_mutex_policy
        {
            .cancellation = cancellation + other.cancellation,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .continuation_type = continuation_type + other.continuation_type,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
            .ordering = ordering + other.ordering,
        };
    }

    friend constexpr bool operator==(
        const async_mutex_policy& lhs,
        const async_mutex_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_mutex_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
&& is_awaiter_cardinality_policy<decltype(Policy::awaiter_cardinality)>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& is_await_result_on_destruction_policy<decltype(Policy::await_result_on_destruction)>
&& is_ordering_policy<decltype(Policy::ordering)>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_mutex_policy auto default_async_mutex_policy = async_mutex_policy
{
    .cancellation = await_is_not_cancellable{},
    .awaiter_cardinality = multiple_awaiters{},
    .continuation_type = default_continuation_type{},
    .await_result_on_destruction = noop_on_destroy{},
    .ordering = fifo_ordering{},
};

template<
    auto Policy
>
class async_mutex_types
{
public:
    static constexpr is_async_mutex_policy auto policy = default_async_mutex_policy + Policy;

    using await_cancellation_policy = decltype(policy.cancellation);
    using awaiter_list_mutex_type = awaiter_list_mutex<await_cancellation_policy>;
    using awaiter_cardinality = decltype(policy.awaiter_cardinality);
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto Policy = Policies::unspecified{}
>
class async_mutex
    :
private async_mutex_types<Policy>,
private detail::immovable_object,
private async_mutex_types<Policy>::awaiter_list_mutex_type
{
public:
    using lock_type = std::unique_lock<async_mutex>;
    using async_mutex::async_mutex_types::policy;
    using typename async_mutex::async_mutex_types::awaiter_cardinality;
    using typename async_mutex::async_mutex_types::continuation_type;

private:
    struct UnlockedState {};
    struct DestroyedState {};
    struct LockedState;

public:
    class [[nodiscard]] lock_operation
        :
        private immovable_object,
        public awaiter_list_entry<awaiter_cardinality, lock_operation>
    {
        friend class async_mutex;

        async_mutex* m_mutex;

        continuation_type m_continuation;

        lock_operation(
            async_mutex* mutex
        ) :
            m_mutex(mutex)
        {}

    public:
        bool await_ready() const noexcept { return false; }

        bool await_suspend(
            continuation_type continuation
        ) noexcept
        {
            m_continuation = continuation;

            auto nextStateLambda = [&](
                state_type previousState
                ) -> state_type
            {
                if (previousState == UnlockedState{})
                {
                    return LockedNoWaitersState;
                }

                this->set_next(previousState.template as<LockedState>());
                return this;
            };

            auto previousState = compare_exchange_weak_loop(
                m_mutex->m_state,
                nextStateLambda
            );

            return previousState != UnlockedState{};
        }

        void resume()
        {
            m_continuation.resume();
        }

        void resume_on_mutex_destruction()
        {
            m_mutex = nullptr;
            m_continuation.resume();
        }

        void await_resume() noexcept(noexcept(resume_from_destruction_of_awaitable_object(policy.await_result_on_destruction)))
        {
            if (!m_mutex)
            {
                resume_from_destruction_of_awaitable_object(
                    policy.await_result_on_destruction);
            }
        }
    };

    class [[nodiscard]] scoped_lock_operation
        :
        private immovable_object
    {
        friend class async_mutex;

        async_mutex& m_mutex;
        lock_operation m_lockOperation;

        scoped_lock_operation(
            async_mutex& mutex
        ) :
            m_mutex{mutex},
            m_lockOperation{&mutex}
        {}

    public:
        bool await_ready() const noexcept 
        { 
            return m_lockOperation.await_ready(); 
        }

        bool await_suspend(
            coroutine_handle<> continuation
        ) noexcept
        {
            return m_lockOperation.await_suspend(
                continuation);
        }

        [[nodiscard]] lock_type await_resume() noexcept
        {
            return lock_type { m_mutex, adopt_lock };
        }
    };

private:

    typedef atomic_state<
        SingletonState<UnlockedState>,
        SingletonState<DestroyedState>,
        StateSet<LockedState, lock_operation*>
    > atomic_state_type;
    typedef atomic_state_type::state_type state_type;

    static inline const state_type LockedNoWaitersState = nullptr;

    atomic_state_type m_state = UnlockedState{};
    lock_operation* m_awaiters = nullptr;

public:
    bool try_lock() noexcept
    {
        state_type expectedState = UnlockedState{};
        return m_state.compare_exchange_strong(
            expectedState,
            LockedNoWaitersState,
            std::memory_order_acquire
        );
    }

    [[nodiscard]] lock_type try_scoped_lock() noexcept
    {
        if (try_lock())
        {
            return lock_type{ *this, std::adopt_lock };
        }
        else
        {
            return lock_type{};
        }
    }

    // We name this method lock_async
    // so that std::unique_lock::lock cannot find it.
    lock_operation lock_async()  noexcept
    {
        return lock_operation{ this };
    }

    scoped_lock_operation scoped_lock_async() noexcept
    {
        return scoped_lock_operation{ *this };
    }

    void unlock() noexcept
    {
        // We desire to service awaiters in order that they requested awaiting.
        // This prevents starvation.
        // We maintain the ordered list in m_awaiters;
        // when that empties out, we copy the atomically added awaiters into
        // m_awaiters.
        if (!m_awaiters)
        {
            state_type previousState = m_state.load(std::memory_order_relaxed);
            state_type nextState = nullptr;
            lock_operation* awaiters;
            do
            {
                if (previousState.template is<LockedState>())
                {
                    awaiters = previousState.template as<LockedState>();
                }
                else
                {
                    awaiters = nullptr;
                }
                
                if (awaiters)
                {
                    nextState = LockedNoWaitersState;
                }
                else
                {
                    nextState = UnlockedState{};
                }
            } while (!m_state.compare_exchange_weak(
                previousState,
                nextState,
                std::memory_order_acq_rel
            ));

            reverse_and_prepend_awaiter_list(
                awaiters,
                &m_awaiters);
        }

        if (m_awaiters)
        {
            auto awaiter = m_awaiters;
            m_awaiters = m_awaiters->next();

            // This has the potential to overflow the stack.
            // We expect callers to be using suspend_result.
            awaiter->resume();
        }

        return;
    }

    ~async_mutex()
        requires (policy.await_result_on_destruction == noop_on_destroy{})
    = default;

    ~async_mutex()
        requires (policy.await_result_on_destruction != noop_on_destroy{})
    {
        invoke_on_awaiters(
            m_awaiters,
            [](auto awaiter)
            {
                awaiter->resume_on_mutex_destruction();
            }
        );

        auto previousState = m_state.exchange(
            DestroyedState{},
            std::memory_order_acquire);

        if (previousState.template is<LockedState>())
        {
            invoke_on_awaiters(
                previousState.template as<LockedState>(),
                [](auto awaiter)
                {
                    awaiter->resume_on_mutex_destruction();
                }
            );
        }
    }
};

} // namespace Phantom::Coroutines
#endif
