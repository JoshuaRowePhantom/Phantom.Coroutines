#include "StandardIncludes.h"
#include "Phantom.System/async_utility.h"

namespace Phantom
{

TEST(as_awaitable_tests, as_awaitable_can_return_ordinary_integer_value_without_waiting)
{
    auto awaitable = as_awaitable(5);
    EXPECT_TRUE(std::move(awaitable).await_ready());
    EXPECT_EQ(5, std::move(awaitable).await_resume());
}

struct as_awaitable_test_move_only_class : public std::string
{
    as_awaitable_test_move_only_class(
        std::string value
    ) : std::string(value)
    {}

    as_awaitable_test_move_only_class(
        const as_awaitable_test_move_only_class&
    ) = delete;

    as_awaitable_test_move_only_class(
        as_awaitable_test_move_only_class&& other
    ) noexcept : std::string(other)
    {}
};

TEST(as_awaitable_tests, as_awaitable_can_return_move_only_class)
{
    auto sourceValue = as_awaitable_test_move_only_class("foo");
    auto awaitable = as_awaitable(std::move(sourceValue));
    EXPECT_TRUE(awaitable.await_ready());
    auto value = move(awaitable).await_resume();
    EXPECT_EQ(std::string("foo"), std::string(value));
}

TEST(as_awaitable_tests, as_awaitable_can_return_ordinary_class)
{
    std::string stringValue("foo");
    auto awaitable = as_awaitable(stringValue);
    EXPECT_TRUE(awaitable.await_ready());
    auto value = move(awaitable).await_resume();
    EXPECT_EQ(std::string("foo"), value);
}

TEST(as_awaitable_tests, as_awaitable_can_co_await_returned_value)
{
    run_async([]() -> Coroutines::task<>
    {
        auto result = co_await as_awaitable(
            std::string("foo"));

        EXPECT_EQ(std::string("foo"), result);
    });
}

TEST(as_awaitable_tests, as_awaitable_can_co_await_returned_task)
{
    run_async([]() -> Coroutines::task<>
    {
        Coroutines::task<std::string> awaitable = as_awaitable(
            []() -> Coroutines::task<std::string>
        {
            co_return "foo";
        }());

        auto result = co_await std::move(awaitable);
        EXPECT_EQ(std::string("foo"), result);
    });
}

}