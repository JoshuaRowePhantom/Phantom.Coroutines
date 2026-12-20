#include <gtest/gtest.h>
#include "Phantom.Coroutines/detail/config_macros.h"
#if defined(PHANTOM_COROUTINES_TESTING_SINGLE_MODULE)
import std;
import Phantom.Coroutines;
#elif defined(PHANTOM_COROUTINES_TESTING_MODULES)
import std;
import Phantom.Coroutines.awaitable_value;
import Phantom.Coroutines.sync_wait;
import Phantom.Coroutines.task;
#elif defined(PHANTOM_COROUTINES_TESTING_HEADERS)
#include <concepts>
#include <memory>
#include <string>
#include <type_traits>
#include <utility>
#include "Phantom.Coroutines/awaitable_value.h"
#include "Phantom.Coroutines/sync_wait.h"
#include "Phantom.Coroutines/task.h"
#endif

namespace Phantom::Coroutines
{
TEST(awaitable_value_test, is_immediately_ready)
{
    awaitable_value awaiter{ 5 };
    static_assert(std::same_as<decltype(awaiter), awaitable_value<int>>);
    static_assert(std::is_nothrow_constructible_v<awaitable_value<int>, int&&>);
    EXPECT_TRUE(awaiter.await_ready());
    EXPECT_EQ(5, awaiter.await_resume());
}

TEST(awaitable_value_test, preserves_mutable_lvalue_reference)
{
    int value = 7;
    awaitable_value awaiter{ value };
    static_assert(std::same_as<decltype(awaiter.await_resume()), int&>);
    EXPECT_EQ(&value, &awaiter.await_resume());
    awaiter.await_resume() = 9;
    EXPECT_EQ(9, value);
}

TEST(awaitable_value_test, preserves_const_lvalue_reference)
{
    const std::string value = "reference";
    awaitable_value awaiter{ value };
    static_assert(std::same_as<decltype(awaiter.await_resume()), const std::string&>);
    EXPECT_EQ(&value, &awaiter.await_resume());
    EXPECT_EQ("reference", awaiter.await_resume());
}

TEST(awaitable_value_test, owns_move_only_temporary)
{
    awaitable_value awaiter{ std::make_unique<int>(13) };
    auto result = awaiter.await_resume();
    ASSERT_NE(nullptr, result);
    EXPECT_EQ(13, *result);
}

TEST(awaitable_value_test, can_be_awaited_without_suspending)
{
    auto result = sync_wait([]() -> task<int>
    {
        co_return co_await awaitable_value{ 17 };
    });
    EXPECT_EQ(17, result);
}

TEST(awaitable_value_test, can_await_move_only_value)
{
    sync_wait([]() -> task<>
    {
        auto result = std::move(co_await awaitable_value{ std::make_unique<int>(19) });
        EXPECT_NE(nullptr, result);
        EXPECT_EQ(19, *result);
    });
}
}
