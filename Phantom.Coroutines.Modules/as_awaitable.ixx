export module Phantom.Coroutines.as_awaitable;

import std;
import Phantom.Coroutines.type_traits;

namespace Phantom::Coroutines
{
export template<typename T>
concept can_co_await = is_awaitable<T>;

template<typename T>
inline constexpr bool can_co_await_v = can_co_await<T>;

export template<typename Callable, typename... Args>
inline constexpr bool has_co_awaitable_result_v =
    can_co_await<std::invoke_result_t<Callable, Args...>>;

export template<can_co_await T>
decltype(auto) as_awaitable(T&& value)
{
    return std::forward<T>(value);
}

template<typename T>
class [[nodiscard]] simple_awaitable : public std::suspend_never
{
    T m_value;

public:
    explicit simple_awaitable(T&& value)
        : m_value(std::forward<T>(value))
    {}

    T&& await_resume() noexcept
    {
        return std::forward<T>(m_value);
    }
};

export template<typename T>
    requires (!can_co_await<T>)
auto as_awaitable(T&& value)
{
    return simple_awaitable<T>(std::forward<T>(value));
}

export template<typename From, typename To>
concept as_awaitable_convertible_to = requires
{
    requires std::convertible_to<
        awaitable_result_type_t<decltype(as_awaitable(std::declval<From>()))>, To>;
};

export template<typename Callable, typename... Args>
decltype(auto) invoke_as_awaitable(Callable&& callable, Args&&... args)
{
    if constexpr (std::is_void_v<std::invoke_result_t<Callable, Args...>>)
    {
        std::invoke(std::forward<Callable>(callable), std::forward<Args>(args)...);
        return std::suspend_never{};
    }
    else if constexpr (std::is_lvalue_reference_v<std::invoke_result_t<Callable, Args...>>)
    {
        return as_awaitable(
            std::invoke(std::forward<Callable>(callable), std::forward<Args>(args)...));
    }
    else
    {
        auto result = as_awaitable(
            std::invoke(std::forward<Callable>(callable), std::forward<Args>(args)...));
        return result;
    }
}
}
