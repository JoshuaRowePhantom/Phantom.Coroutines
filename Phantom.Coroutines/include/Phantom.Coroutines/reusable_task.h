#ifndef PHANTOM_COROUTINES_INCLUDE_RESUSABLE_TASK_H
#define PHANTOM_COROUTINES_INCLUDE_RESUSABLE_TASK_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <concepts>
#include <utility>
#include "detail/core_task.h"
#include "detail/coroutine.h"
#include "policies.h"
#else
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Cancellation = Policies::unspecified,
    typename Continuation = Policies::unspecified,
    typename AwaiterCardinality = Policies::unspecified,
    typename AwaitResultOnDestruction = Policies::unspecified
>
struct reusable_task_policy : Policies::policy
{
    Cancellation cancellation;
    Continuation continuation_type;
    AwaiterCardinality awaiter_cardinality;
    AwaitResultOnDestruction await_result_on_destruction;

    constexpr auto operator+(Policies::is_specified auto other) const
    {
        return Coroutines::reusable_task_policy
        {
            .cancellation = cancellation + other.cancellation,
            .continuation_type = continuation_type + other.continuation_type,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
        };
    }

    friend constexpr bool operator==(const reusable_task_policy&, const reusable_task_policy&) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_reusable_task_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& is_concrete_policy<decltype(Policy::awaiter_cardinality), single_awaiter>
&& is_concrete_policy<decltype(Policy::await_result_on_destruction), noop_on_destroy>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_reusable_task_policy auto default_reusable_task_policy = reusable_task_policy
{
    .cancellation = await_is_not_cancellable{},
    .continuation_type = default_continuation_type{},
    .awaiter_cardinality = single_awaiter{},
    .await_result_on_destruction = noop_on_destroy{},
};

namespace detail
{

template<auto Policy>
struct reusable_task_types
{
    static constexpr is_reusable_task_policy auto policy = default_reusable_task_policy + Policy;
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result,
    auto Policy = Policies::unspecified{}
>
using reusable_task_promise = core_task_promise<
    Result,
    typename reusable_task_types<Policy>::continuation_type,
    core_reusable_task_promise_base,
    reusable_task_types<Policy>::policy
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Promise
> using basic_reusable_task = core_task<Promise>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result = void,
    auto Policy = Policies::unspecified{}
> using reusable_task = basic_reusable_task<reusable_task_promise<Result, Policy>>;

// Make a reusable_task from a value. The resulting
// task will already be completed, and can be used and reused
// as many times as desired, including by multiple threads.
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result,
    typename Task = reusable_task<Result>
> Task make_reusable_task_from_value(
    Result&& result
)
{
    auto lambda = [&]() -> Task
    {
        co_return std::forward<Result>(result);
    };
    auto task = lambda();
    auto awaiter = task.when_ready();
    awaiter.await_ready();
    awaiter.await_suspend(noop_coroutine()).resume();

    return std::move(task);
}

// Make a completed reusable_task that returns void. The resulting
// task will already be completed, and can be used and reused
// as many times as desired, including by multiple threads.
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Task = reusable_task<>
> Task make_reusable_task_from_void()
{
    auto lambda = [&]() -> Task
    {
        co_return;
    };
    auto task = lambda();
    auto awaiter = task.when_ready();
    awaiter.await_ready();
    awaiter.await_suspend(noop_coroutine()).resume();

    return std::move(task);
}

}

PHANTOM_COROUTINES_MODULE_EXPORT
using detail::basic_reusable_task;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::reusable_task_promise;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::reusable_task;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::make_reusable_task_from_value;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::make_reusable_task_from_void;

}

#endif
