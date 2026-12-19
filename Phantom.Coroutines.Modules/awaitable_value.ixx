export module Phantom.Coroutines.awaitable_value;

import std;

namespace Phantom::Coroutines
{
export template<typename Value>
class [[nodiscard]] awaitable_value : public std::suspend_never
{
    Value m_value;

public:
    explicit awaitable_value(Value&& value)
        noexcept(std::is_nothrow_constructible_v<Value, Value&&>)
        : m_value(std::forward<Value>(value))
    {}

    Value&& await_resume() noexcept
    {
        return std::forward<Value>(m_value);
    }
};

export template<typename Value>
awaitable_value(Value&&) -> awaitable_value<Value>;
}
