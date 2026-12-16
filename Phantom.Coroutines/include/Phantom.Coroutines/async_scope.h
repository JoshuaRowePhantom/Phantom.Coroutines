#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_SCOPE_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_SCOPE_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES

#include <assert.h>
#include <atomic>
#include <concepts>
#include <exception>
#include <functional>
#include <tuple>
#include <utility>
#include "detail/config_macros.h"
#include "detail/coroutine.h"
#include "final_suspend_transfer.h"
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
    typename Continuation = Policies::unspecified,
    typename Cardinality = Policies::unspecified,
    typename AwaitResultOnDestruction = Policies::unspecified,
    typename UseAfterJoin = Policies::unspecified
>
struct async_scope_policy : Policies::policy
{
    Cancellation cancellation;
    Continuation continuation_type;
    Cardinality awaiter_cardinality;
    AwaitResultOnDestruction await_result_on_destruction;
    UseAfterJoin use_after_join;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_scope_policy
        {
            .cancellation = cancellation + other.cancellation,
            .continuation_type = continuation_type + other.continuation_type,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
            .use_after_join = use_after_join + other.use_after_join,
        };
    }

    friend constexpr bool operator==(
        const async_scope_policy& lhs,
        const async_scope_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_scope_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& is_concrete_policy<decltype(Policy::awaiter_cardinality), single_awaiter>
&& (
    is_concrete_policy<decltype(Policy::await_result_on_destruction), noop_on_destroy>
    || is_concrete_policy<decltype(Policy::await_result_on_destruction), fail_on_destroy_with_awaiters>
)
&& is_concrete_policy<decltype(Policy::use_after_join), fail_on_use_after_join>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_scope_policy auto default_async_scope_policy = async_scope_policy
{
    .cancellation = await_is_not_cancellable{},
    .continuation_type = default_continuation_type{},
    .awaiter_cardinality = single_awaiter{},
    .await_result_on_destruction = fail_on_destroy_with_awaiters{},
    .use_after_join = fail_on_use_after_join{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto Policy = Policies::unspecified{}
>
class async_scope : Policies::policy_consumer
{
public:
    static constexpr is_async_scope_policy auto policy = default_async_scope_policy + Policy;
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;

private:
    std::atomic<std::size_t> m_outstandingTasks = 1;
    continuation_type m_continuation;
    coroutine_handle<> m_coroutineToDestroy;

#ifndef NDEBUG
    std::atomic_flag m_isJoined;
#endif

    class [[nodiscard]] join_awaiter
    {
        friend class async_scope;

        async_scope& m_asyncScope;

        join_awaiter(
            async_scope& asyncScope
        ) :
            m_asyncScope{ asyncScope }
        {}

    public:
        bool await_ready() const noexcept
        {
            return false;
        }

        bool await_suspend(
            continuation_type continuation
        ) noexcept
        {
#ifndef NDEBUG
            assert(!m_asyncScope.m_isJoined.test());
#endif
            m_asyncScope.m_continuation = continuation;
            if (m_asyncScope.m_outstandingTasks.fetch_sub(1, std::memory_order_acquire) == 1)
            {
                return false;
            }
            return true;
        }

        void await_resume()
        {
#ifndef NDEBUG
            assert(!m_asyncScope.m_isJoined.test_and_set());
#endif
            if (m_asyncScope.m_coroutineToDestroy)
            {
                m_asyncScope.m_coroutineToDestroy.resume();
            }
        }
    };

    class promise;
    class future
    {
    public:
        typedef promise promise_type;
    };

    class promise
    {
        async_scope& m_asyncScope;

    public:
        promise(
            async_scope& asyncScope,
            auto& awaiter
        ) :
            m_asyncScope{ asyncScope }
        {
            std::ignore = awaiter;
        }

        ~promise()
        {
        }

        suspend_never initial_suspend() const noexcept
        {
            return suspend_never{};
        }

        future get_return_object()
        {
            return future{};
        }

        void return_void()
        {
        }

        void unhandled_exception() noexcept
        {
            std::terminate();
        }

        suspend_never final_suspend() noexcept
        {
            return suspend_never{};
        }
    };

    // Implemented here instead of promise::final_suspend due to bug in code gen for symmetric transfer.
    struct join_resumer
    {
        async_scope& m_asyncScope;

        bool await_ready() const noexcept
        {
            return false;
        }

        auto await_suspend(
            coroutine_handle<> coroutineToDestroy
        ) noexcept
        {
            m_asyncScope.m_coroutineToDestroy = coroutineToDestroy;
            if constexpr (is_coroutine_handle<continuation_type>)
            {
                return m_asyncScope.m_continuation;
            }
            else
            {
                m_asyncScope.m_continuation.resume();
            }
        }

        void await_resume() const noexcept
        {
        }
    };

    future await_impl(
        std::invocable<> auto function
    )
    {
        co_await std::invoke(function);
        if (m_outstandingTasks.fetch_sub(1, std::memory_order_acq_rel) == 1)
        {
            co_await join_resumer{ *this };
        }
    }

public:
    void spawn(
        is_awaitable auto&& awaiter
    )
    {
        return spawn([&]() -> decltype(auto)
        {
            if constexpr (std::is_lvalue_reference_v<decltype(awaiter)>)
            {
                return (awaiter);
            }
            else
            {
                return detail::remove_rvalue_reference_t<decltype(awaiter)>(std::move(awaiter));
            }
        });
    }

    void spawn(
        std::invocable<> auto&& function
    )
    {
#ifndef  NDEBUG
        assert(!m_isJoined.test());
#endif

        m_outstandingTasks.fetch_add(
            1,
            std::memory_order_relaxed);

        await_impl(
            std::forward<decltype(function)>(function)
        );
    }

    join_awaiter join()
    {
        return join_awaiter{ *this };
    }
};

} // namespace Phantom::Coroutines
#endif
