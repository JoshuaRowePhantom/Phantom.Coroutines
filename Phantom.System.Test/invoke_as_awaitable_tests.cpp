#include "StandardIncludes.h"
#include "Phantom.System/async_utility.h"

namespace Phantom
{

TEST(invoke_as_awaitable_tests, can_invoke_nonasync_lambda)
{
    run_async(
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
    run_async(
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
    run_async(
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
}