#ifndef PHANTOM_COROUTINES_INCLUDE_TASK_H
#define PHANTOM_COROUTINES_INCLUDE_TASK_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <concepts>
#include "detail/config_macros.h"
#include "detail/core_task.h"
#include "detail/coroutine.h"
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
    typename AwaiterCardinality = Policies::unspecified,
    typename AwaitResultOnDestruction = Policies::unspecified
>
struct task_policy : Policies::policy
{
    Cancellation cancellation;
    Continuation continuation_type;
    AwaiterCardinality awaiter_cardinality;
    AwaitResultOnDestruction await_result_on_destruction;

    constexpr auto operator+(Policies::is_specified auto other) const
    {
        return Coroutines::task_policy
        {
            .cancellation = cancellation + other.cancellation,
            .continuation_type = continuation_type + other.continuation_type,
            .awaiter_cardinality = awaiter_cardinality + other.awaiter_cardinality,
            .await_result_on_destruction = await_result_on_destruction + other.await_result_on_destruction,
        };
    }

    friend constexpr bool operator==(const task_policy&, const task_policy&) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_task_policy =
is_concrete_policy<decltype(Policy::cancellation), await_is_not_cancellable>
&& is_continuation_type_policy<decltype(Policy::continuation_type)>
&& is_concrete_policy<decltype(Policy::awaiter_cardinality), single_awaiter>
&& is_concrete_policy<decltype(Policy::await_result_on_destruction), noop_on_destroy>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_task_policy auto default_task_policy = task_policy
{
    .cancellation = await_is_not_cancellable{},
    .continuation_type = default_continuation_type{},
    .awaiter_cardinality = single_awaiter{},
    .await_result_on_destruction = noop_on_destroy{},
};

namespace detail
{

template<auto Policy>
struct task_types
{
    static constexpr is_task_policy auto policy = default_task_policy + Policy;
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result,
    auto Policy = Policies::unspecified{}
> 
using task_promise = core_task_promise<
    Result,
    typename task_types<Policy>::continuation_type,
    core_non_reusable_task_promise_base,
    task_types<Policy>::policy
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Promise
> using basic_task = core_task<Promise>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result = void,
    auto Policy = Policies::unspecified{}
> using task = basic_task<task_promise<Result, Policy>>;

}

PHANTOM_COROUTINES_MODULE_EXPORT
using detail::basic_task;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::task;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::task_promise;

}

#endif
