#ifndef PHANTOM_COROUTINES_INCLUDE_POLICIES_H
#define PHANTOM_COROUTINES_INCLUDE_POLICIES_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include<concepts>
#include<type_traits>
#include "detail/config_macros.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

namespace Policies
{

// This namespace defines the policy framework used to configure behaviors of coroutine primtiives.
//
// A primitive declares a policy template type:
//      template <...> struct primitive_policy : policy
// 
// A primitive declares a default policy value:
//      constexpr auto default_primitive_policy = primitive_policy<...>{ .value1 = ...; .value2 = ...; };
// 
// Such a type is expected to declare an operator+ that combines two primitive_policy values into one
// using the Combine() primitive.
//
// The primitive itself should accept a template parameter value,
// combine it with its own defaults:
// 
// template<auto Policy = default_primitive_policy>
// struct primitive : policy_consumer<Policy, default_primitive_policy>
// {
//     static constexpr auto policy = default_primitive_policy + Policy;
//     // Use the policy.
// };
// 

// Represent a type as a value.
// This is used to provide data that cannot be used directly as a value,
// such as a type used for other purposes instead of 
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> struct policy_type;

// Discern if a type is a policy_type<T> instance
template<
    typename T
> constexpr bool is_policy_type_v = false;

template<
    typename T
> requires std::derived_from<T, policy_type<typename T::type>>
constexpr bool is_policy_type_v<T> = true;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
>
concept is_policy_type = is_policy_type_v<T>;
// Given a policy_type value, extract the type it refers to.
// For example, policy_type_t<policy_type<int>{}> is int.
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto PolicyType
>
using policy_type_t = typename decltype(PolicyType)::type;

PHANTOM_COROUTINES_MODULE_EXPORT
struct unspecified;

// Used to disambiguate operator+ overloads.
// Policies should use the syntax:
// 
//  constexpr auto operator+(
//      Policies::is_specified auto other
//  ) const
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_unspecified = std::same_as<unspecified, std::remove_cvref_t<T>>;

// Used to disambiguate operator+ overloads.
// Policies should use the syntax:
// 
//  constexpr auto operator+(
//      Policies::is_specified auto other
//  ) const
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_specified = !is_unspecified<T>;

// Represent an unspecified value in a policy template.
// This is used as a placeholder so that users need not specify
// every value in a policy.
PHANTOM_COROUTINES_MODULE_EXPORT
struct unspecified
{
    // Combining an unspecified value with a specified value always produces the specified value
    friend constexpr auto operator+(
        const unspecified&,
        const is_specified auto& other
        )
    {
        return other;
    }

    friend constexpr auto operator+(
        const is_specified auto& other,
        const unspecified&
        )
    {
        return other;
    }

    friend constexpr auto operator+(
        const unspecified&,
        const unspecified&
        )
    {
        return unspecified{};
    }

    friend constexpr auto operator==(
        const unspecified&,
        const unspecified&
        )
    {
        return true;
    }

    friend constexpr auto operator!=(
        const unspecified&,
        const unspecified&
        )
    {
        return false;
    }

    friend constexpr auto operator==(
        const auto& other,
        const unspecified&
        )
    {
        return false;
    }


    friend constexpr auto operator==(
        const unspecified&,
        const auto& other
        )
    {
        return false;
    }

    friend constexpr auto operator!=(
        const auto& other,
        const unspecified&
        )
    {
        return true;
    }


    friend constexpr auto operator!=(
        const unspecified&,
        const auto& other
        )
    {
        return true;
    }
};

// Base class for policy objects, used to inherit default operators.
PHANTOM_COROUTINES_MODULE_EXPORT
struct policy
{
    using unspecified = Policies::unspecified;

    template<
        typename T
    > using policy_type = Policies::policy_type<T>;

    template<
        auto V
    >
    using policy_type_t = Policies::policy_type_t<V>;

    friend constexpr bool operator==(
        const policy&,
        const policy&
        ) = default;

    template<
        std::derived_from<policy> Left,
        std::derived_from<policy> Right
    >
    friend constexpr bool operator==(
        const Left&,
        const Right&
        )
        requires (!std::same_as<Left, Right>)
    {
        return false;
    }

    template<
        std::derived_from<policy> Left,
        std::derived_from<policy> Right
    >
    friend constexpr bool operator!=(
        const Left&,
        const Right&
        )
        requires (!std::same_as<Left, Right>)
    {
        return true;
    }

    // For policy-derived types that do not provide their own operator+,
    // this combines them by choosing the right-most value.
    template<
        std::derived_from<policy> Left,
        std::derived_from<policy> Right
    >
        requires (!requires (Left left, Right right)
    {
        left.operator+(right);
    })
    friend constexpr auto operator+(
        const Left&,
        const Right& right
        )
    {
        return right;
    }
};

// Represent a type as a value.
// This is used to provide data that cannot be used directly as a value,
// such as a type used for other purposes instead of 
PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> struct policy_type : std::type_identity<T>, policy
{
    // Compare two policy_type values for equality.
    // For example, policy_type<int>{} == policy_type<int>{} is true,
    // but policy_type<int>{} == policy_type<float>{} is false.
    template<
        typename U
    >
    friend constexpr bool operator==(
        const policy_type&,
        const policy_type<U>&
        )
    {
        return std::is_same_v<T, U>;
    }
};

// Base class for policy consumers, used to inherit utility names.
// policy_consumer-derived classes are expected to declare a public static constexpr auto policy value, 
// which is the result of combining the default policy with the user-specified policy.
PHANTOM_COROUTINES_MODULE_EXPORT
struct policy_consumer
{
    template<
        auto V
    >
    using policy_type_t = Policies::policy_type_t<V>;

    static constexpr auto policies(
        const auto&... policyValues)
    {
        return (policyValues + ...);
    }
};

}

PHANTOM_COROUTINES_MODULE_EXPORT
struct concrete_policy : Policies::policy
{
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename TPolicy,
    typename TBasePolicy
> concept is_concrete_policy =
std::is_base_of_v<TBasePolicy, TPolicy>
&&
std::is_base_of_v<concrete_policy, TPolicy>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename BasePolicy
> struct policy_selector
{
    template<
        typename T
    > static constexpr bool is_policy = is_concrete_policy<T, BasePolicy>;
};

namespace detail
{
template<
    typename PolicySelector,
    typename ... Policies
> struct select_policy_impl
{
    static_assert(detail::always_false<PolicySelector>, "Policy list does not contain desired policy.");
};

template<
    typename PolicySelector,
    typename MatchingPolicy,
    typename ... Policies
>
    requires (PolicySelector::template is_policy<MatchingPolicy>)
struct select_policy_impl<
    PolicySelector,
    MatchingPolicy,
    Policies...
>
{
    using type = MatchingPolicy;
};

template<
    typename PolicySelector,
    typename NotMatchingPolicy,
    typename ... Policies
>
    requires (!PolicySelector::template is_policy<NotMatchingPolicy>)
struct select_policy_impl<
    PolicySelector,
    NotMatchingPolicy,
    Policies...
> : public select_policy_impl<PolicySelector, Policies...>
{
};

}

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename PolicySelector,
    typename ... Policies
> using select_policy = typename detail::select_policy_impl<PolicySelector, Policies...>::type;


PHANTOM_COROUTINES_MODULE_EXPORT
struct await_cancellation_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct await_is_cancellable : public await_cancellation_policy, public concrete_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct await_is_not_cancellable : public await_cancellation_policy, public concrete_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_await_cancellation_policy =
is_concrete_policy<T, await_cancellation_policy>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_await_cancellation_policy = select_policy<
    policy_selector<await_cancellation_policy>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
struct awaiter_cardinality_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct single_awaiter : public awaiter_cardinality_policy, public concrete_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct multiple_awaiters : public awaiter_cardinality_policy, public concrete_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_awaiter_cardinality_policy = 
is_concrete_policy<
    T,
    awaiter_cardinality_policy
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_awaiter_cardinality_policy = select_policy<
    policy_selector<awaiter_cardinality_policy>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
struct await_result_on_destruction_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct throw_on_destroy : public await_result_on_destruction_policy, public concrete_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct noop_on_destroy : public await_result_on_destruction_policy, public concrete_policy {};
PHANTOM_COROUTINES_MODULE_EXPORT
struct fail_on_destroy_with_awaiters : public await_result_on_destruction_policy, public concrete_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_await_result_on_destruction_policy =
is_concrete_policy<
    T,
    await_result_on_destruction_policy
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_await_result_on_destruction_policy = select_policy<
    policy_selector<await_result_on_destruction_policy>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T = void
> struct continuation_type;

template<> struct continuation_type<void>
{};

template<
    typename T
> struct continuation_type :
    concrete_policy,
    continuation_type<void>
{
    using type = T;
};

PHANTOM_COROUTINES_MODULE_EXPORT
using default_continuation_type = continuation_type<coroutine_handle<>>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_continuation_type_policy = is_concrete_policy<T, continuation_type<>>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_continuation_type_policy = select_policy<
    policy_selector<continuation_type<>>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_continuation_type = typename select_continuation_type_policy<Policies...>::type;

PHANTOM_COROUTINES_MODULE_EXPORT
struct use_after_join_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_use_after_join_policy =
is_concrete_policy<T, use_after_join_policy>;

// throw_on_use_after_join causes exceptions to be thrown at runtime
// if a primitive is used after its join() method is called.
PHANTOM_COROUTINES_MODULE_EXPORT
struct throw_on_use_after_join : use_after_join_policy, concrete_policy {};
// fail_on_use_after_join causes assertion failures in debug builds
// if a primitive is used after its join() method is called.
PHANTOM_COROUTINES_MODULE_EXPORT
struct fail_on_use_after_join : use_after_join_policy, concrete_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_use_after_join_policy = select_policy<
    policy_selector<use_after_join_policy>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T = void
> struct base_promise_type;

template<>
struct base_promise_type<void>
{};

template<
    typename T
> struct base_promise_type
    :
    concrete_policy,
    base_promise_type<>
{
    using type = T;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_base_promise_type_policy =
is_concrete_policy<T, base_promise_type<>>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_base_promise_type_policy = select_policy<
    policy_selector<base_promise_type<>>,
    Policies...
>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_base_promise_type = typename select_base_promise_type_policy<Policies...>::type;


PHANTOM_COROUTINES_MODULE_EXPORT
struct ordering_policy {};
// The user has no ordering preference.
PHANTOM_COROUTINES_MODULE_EXPORT
struct no_ordering_preference : public ordering_policy, concrete_policy {};
// The user requires that any available operation be immediately serviced.
PHANTOM_COROUTINES_MODULE_EXPORT
struct first_available_ordering : public ordering_policy, concrete_policy {};
// The user requires strict FIFO ordering.
// Generally, FIFO ordering is relaxed for simultaneous operations, but all
// operations queue operations that happens-before a dequeue operation
// will be serviced in FIFO order.
PHANTOM_COROUTINES_MODULE_EXPORT
struct fifo_ordering : public ordering_policy, concrete_policy {};
// The user requires bounded ordering, but not necessarily strict FIFO.
PHANTOM_COROUTINES_MODULE_EXPORT
struct bounded_ordering : public ordering_policy, concrete_policy {};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename T
> concept is_ordering_policy =
is_concrete_policy<T, ordering_policy>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename ... Policies
> using select_ordering_policy = select_policy<
    policy_selector<ordering_policy>,
    Policies...
>;

}
#endif
