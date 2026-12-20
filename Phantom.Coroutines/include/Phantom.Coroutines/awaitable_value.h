#ifndef PHANTOM_COROUTINES_INCLUDE_AWAITABLE_VALUE_H
#define PHANTOM_COROUTINES_INCLUDE_AWAITABLE_VALUE_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <coroutine>
#include <type_traits>
#include <utility>
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{
PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Value>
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

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Value>
awaitable_value(Value&&) -> awaitable_value<Value>;
}
#endif
