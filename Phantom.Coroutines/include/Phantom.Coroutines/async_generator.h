#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_GENERATOR_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_GENERATOR_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <concepts>
#include <exception>
#include <iterator>
#include <variant>
#include <type_traits>
#include "detail/config_macros.h"
#include "awaiter_wrapper.h"
#include "extensible_promise.h"
#include "policies.h"
#include "task.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename BasePromise = Policies::unspecified
>
struct async_generator_policy : Policies::policy
{
    BasePromise base_promise_type;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_generator_policy
        {
            .base_promise_type = base_promise_type + other.base_promise_type,
        };
    }

    friend constexpr bool operator==(
        const async_generator_policy& lhs,
        const async_generator_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_generator_policy =
is_base_promise_type_policy<decltype(Policy::base_promise_type)>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_generator_policy auto default_async_generator_policy = async_generator_policy
{
    .base_promise_type = base_promise_type<task_promise<void>>{},
};

namespace detail
{

template<
    auto Policy
>
class async_generator_types
{
public:
    static constexpr is_async_generator_policy auto policy = default_async_generator_policy + Policy;
    using base_promise_type = Policies::policy_type_t<policy.base_promise_type>;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename WrappedAwaitable,
    typename Promise
> class basic_async_generator;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Promise
> class async_generator_yield_awaiter
    :
    public extensible_promise_handle<Promise>
{
public:
    using typename extensible_promise_handle<Promise>::promise_type;
    using typename extensible_promise_handle<Promise>::coroutine_handle_type;

    using extensible_promise_handle<Promise>::extensible_promise_handle;

    bool await_ready() const noexcept 
    {
        return false; 
    }

    coroutine_handle<> await_suspend(
        this auto& self,
        coroutine_handle<>
    )
    {
        return self.promise().continuation();
    }

    void await_resume() const noexcept 
    {
    }
};

template<
    typename Promise
> async_generator_yield_awaiter(Promise&) -> async_generator_yield_awaiter<Promise>;

template<
    typename Promise
> async_generator_yield_awaiter(coroutine_handle<Promise>) -> async_generator_yield_awaiter<Promise>;

PHANTOM_COROUTINES_MODULE_EXPORT
enum class async_generator_current_value_index : std::size_t
{
    // The iterator needs to be advanced,
    // or the underlying coroutine has completed.
    EmptyIndex = 0,
    // The iterator holds a reference to a value.
    ValueRefIndex = 1,
    // The iterator holds a copy of a value.
    ValueIndex = 2,
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    is_derived_instantiation<basic_async_generator> Generator
> class async_generator_iterator;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result,
    typename BasePromise
> class basic_async_generator_promise
    :
    public derived_promise<BasePromise>
{
    using enum async_generator_current_value_index;
public:
    using value_type = Result;
    using async_generator_base_promise_type = BasePromise;

private:
    template<
        is_derived_instantiation<basic_async_generator> Generator
    > friend class async_generator_iterator;

    template<
        is_derived_instantiation<basic_async_generator> Generator
    > friend class async_generator_increment_awaiter;

    template<
        typename Promise
    > friend class async_generator_yield_awaiter;
    
    template<
        typename BaseAwaitable,
        typename Promise
    > friend class basic_async_generator;

    typedef std::variant<
        std::monostate,
        std::reference_wrapper<std::remove_reference_t<value_type>>,
        std::remove_cvref_t<value_type>,
        std::exception_ptr,
        std::monostate
    > current_value_holder_type;

    current_value_holder_type m_currentValue;

public:
    template<
        typename Value
    > auto yield_value(
        this auto&& self,
        Value&& value
    )
    {
        if constexpr (
            std::same_as<std::remove_reference_t<value_type>, std::remove_reference_t<Value>>
            &&
            (
                std::is_reference_v<value_type>
                || std::is_rvalue_reference_v<Value&&>
            ))
        {
            self.m_currentValue.template emplace<std::size_t(ValueRefIndex)>(
                static_cast<std::add_lvalue_reference_t<value_type>>(
                    value));
        }
        else
        {
            self.m_currentValue.template emplace<std::size_t(ValueIndex)>(
                std::forward<Value>(value));
        }

        return async_generator_yield_awaiter{ self };
    }
};

template<
    is_derived_instantiation<basic_async_generator> Generator
> class async_generator_increment_awaiter
{
    using enum async_generator_current_value_index;

    template<
        is_derived_instantiation<basic_async_generator>
    > friend class async_generator_begin_awaiter;

    using promise_type = typename Generator::promise_type;

    Generator& m_generator;

    decltype(auto) promise(
        this auto& self
    )
    {
        return self.m_generator.promise();
    }

    decltype(auto) currentValue(
        this auto& self
    )
    {
        return (self.promise().m_currentValue);
    }

    decltype(auto) awaiter(
        this auto& self
    )
    {
        return self.m_generator.awaiter();
    }

public:
    async_generator_increment_awaiter(
        Generator& generator
    ) : m_generator{generator}
    {}

    auto await_ready(
        this auto&& self,
        auto&&... args
    )
    {
        return
            // If the generator does not refer to a promise,
            // then this increment operation is complete
            !self.m_generator.handle()
            ||
            // Otherwise the increment operation is complete
            // based on the underlying awaiter.
            self.awaiter().await_ready(
                std::forward<decltype(args)>(args)...
            );
    }

    auto await_suspend(
        this auto&& self,
        auto continuation,
        auto&&... args)
    {
        self.currentValue().template emplace<std::size_t(EmptyIndex)>(std::monostate {});

        return self.awaiter().await_suspend(
            continuation,
            std::forward<decltype(args)>(args)...
        );
    }

    auto await_resume(
        this auto&& self
        )
    {
        if (
            // If the generator refers to a promise,
            // then this increment operation should return the current value.
            self.m_generator.handle()
            && 
            (
                self.currentValue().index() == std::size_t(ValueRefIndex)
                || self.currentValue().index() == std::size_t(ValueIndex)
                ))
        {
            return self.awaiter().get_result_value(
                [&]() { return async_generator_iterator<Generator>{ &self.m_generator }; }
            );
        }

        return self.awaiter().await_resume_value(
            [] { return async_generator_iterator<Generator>{}; }
        );
    }
};


template<
    is_derived_instantiation<basic_async_generator> Generator
> class async_generator_begin_awaiter
    :
    public async_generator_increment_awaiter<Generator>
{
    using async_generator_begin_awaiter::async_generator_increment_awaiter::async_generator_increment_awaiter;
};

template<
    typename Generator
> async_generator_begin_awaiter(Generator&) -> async_generator_begin_awaiter<Generator>;

template<
    is_derived_instantiation<basic_async_generator> Generator
> class async_generator_iterator
{
    using enum async_generator_current_value_index;

    friend Generator;
    friend class async_generator_increment_awaiter<Generator>;

    using promise_type = typename Generator::promise_type;
    Generator* m_generator;

    async_generator_iterator(
        Generator* generator
    ) :
        m_generator{ generator }
    {}

    auto& promise(
        this auto& self)
    {
        return self.m_generator->promise();
    }

public:
    async_generator_iterator(
    ) :
        m_generator{nullptr}
    {}

    using value_type = typename promise_type::value_type;
    typedef std::size_t difference_type;
    typedef std::add_lvalue_reference_t<value_type> reference;
    typedef std::input_iterator_tag iterator_category;

    auto operator++(
        this auto&& self)
    {
        self.promise().m_currentValue.template emplace<std::size_t(EmptyIndex)>(std::monostate {});
        return async_generator_increment_awaiter
        { 
            *self.m_generator,
        };
    }

    reference operator*() const noexcept
    {
        if (promise().m_currentValue.index() == std::size_t(ValueIndex))
        {
            return std::get<std::size_t(ValueIndex)>(
                promise().m_currentValue);
        }

        return std::get<std::size_t(ValueRefIndex)>(
            promise().m_currentValue);
    }

    std::remove_reference_t<value_type>* operator->() const noexcept
    {
        return std::addressof(**this);
    }

    explicit operator bool(
        )  const noexcept
    {
        return this->m_generator
            && this->m_generator->handle()
            && this->promise().m_currentValue.index() != std::size_t(EmptyIndex);
    }

    auto operator ==(
        const async_generator_iterator& other
        ) const noexcept
    {
        return m_generator == other.m_generator
            || !*this && !other;
    }

    auto operator !=(
        const async_generator_iterator& other
        ) const noexcept
    {
        return !(*this == other);
    }
};

template<
    typename WrappedAwaitable,
    typename Promise
> class basic_async_generator
    :
    public awaiter_wrapper<WrappedAwaitable>
{
    friend class async_generator_increment_awaiter<basic_async_generator>;
    friend class async_generator_iterator<basic_async_generator>;
    template<
        typename Result,
        typename BasePromise
    > friend class basic_async_generator_promise;

    using awaiter_wrapper_type = basic_async_generator::awaiter_wrapper;
    using awaitable_type = awaiter_wrapper_type::awaiter_type;

public:
    using promise_type = Promise;
    using result_type = typename promise_type::result_type;
    using value_type = typename promise_type::value_type;
    using iterator_type = async_generator_iterator<basic_async_generator>;

public:
    using basic_async_generator::awaiter_wrapper::awaiter_wrapper;

public:
    auto begin()
    {
        return async_generator_begin_awaiter{ *this };
    }

    auto end()
    {
        return iterator_type{};
    }
};

template<
    typename Result,
    auto Policy
> using async_generator_promise = basic_async_generator_promise<
    Result,
    typename async_generator_types<Policy>::base_promise_type
>;

}

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Result,
    auto Policy = Policies::unspecified{}
> class async_generator
    :
    private detail::async_generator_types<Policy>,
    public detail::basic_async_generator<
        basic_task<detail::async_generator_promise<Result, Policy>>,
        detail::async_generator_promise<Result, Policy>
    >
{
    using base_type = detail::basic_async_generator<
        basic_task<detail::async_generator_promise<Result, Policy>>,
        detail::async_generator_promise<Result, Policy>
    >;

public:
    using detail::async_generator_types<Policy>::policy;
    using base_type::base_type;
};

PHANTOM_COROUTINES_MODULE_EXPORT
using detail::basic_async_generator;
PHANTOM_COROUTINES_MODULE_EXPORT
using detail::basic_async_generator_promise;
}
#endif
