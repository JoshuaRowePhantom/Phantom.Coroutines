#include <gtest/gtest.h>
import std;
import Phantom.Coroutines;

namespace Phantom::Coroutines
{
namespace Coroutines = ::Phantom::Coroutines;
using ::Phantom::Coroutines::sync_wait;

TEST(invoke_as_awaitable_tests, can_invoke_nonasync_lambda)
{
    sync_wait(
        []() -> Phantom::Coroutines::task<>
    {
        auto lambda = []() { return 5; };

        auto result = co_await invoke_as_awaitable(
            lambda);

        EXPECT_EQ(5, result);
    });
}

TEST(invoke_as_awaitable_tests, can_invoke_async_lambda)
{
    sync_wait(
        []() -> Phantom::Coroutines::task<>
    {
        auto lambda = []() -> Coroutines::task<int>{ co_return 5; };

        auto result = co_await invoke_as_awaitable(
            lambda);

        EXPECT_EQ(5, result);
    });
}

TEST(invoke_as_awaitable_tests, can_forward_arguments)
{
    sync_wait(
        []() -> Phantom::Coroutines::task<>
    {
        auto lambda = [](
            Coroutines::task<int> t
            ) -> Coroutines::task<int> { co_return co_await std::move(t); };

        auto result = co_await invoke_as_awaitable(
            lambda,
            []() -> Coroutines::task<int> { co_return 5; }());

        EXPECT_EQ(5, result);
    });
}

TEST(invoke_as_awaitable_tests, invokes_void_callable_once)
{
    int calls = 0;
    sync_wait([&]() -> task<>
    {
        co_await invoke_as_awaitable([&] { ++calls; });
    });
    EXPECT_EQ(1, calls);
}

TEST(invoke_as_awaitable_tests, preserves_returned_awaitable_reference)
{
    auto original = []() -> reusable_task<int> { co_return 11; }();
    auto callable = [&]() -> reusable_task<int>& { return original; };
    static_assert(std::same_as<decltype(invoke_as_awaitable(callable)), reusable_task<int>&>);
    EXPECT_EQ(&original, &invoke_as_awaitable(callable));
    EXPECT_EQ(11, sync_wait(invoke_as_awaitable(callable)));
}
}
