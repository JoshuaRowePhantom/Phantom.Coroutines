#include "async_test.h"
#if defined(PHANTOM_COROUTINES_TESTING_SINGLE_MODULE)
import std;
import Phantom.Coroutines;
import Phantom.Coroutines.Test.lifetime_tracker;
#elif defined(PHANTOM_COROUTINES_TESTING_MODULES)
import std;
import Phantom.Coroutines.async_manual_reset_event;
import Phantom.Coroutines.async_promise;
import Phantom.Coroutines.policies;
import Phantom.Coroutines.suspend_result;
import Phantom.Coroutines.sync_wait;
import Phantom.Coroutines.task;
import Phantom.Coroutines.Test.lifetime_tracker;
#elif defined(PHANTOM_COROUTINES_TESTING_HEADERS)
#include <string>
#include "Phantom.Coroutines/async_manual_reset_event.h"
#include "Phantom.Coroutines/async_promise.h"
#include "Phantom.Coroutines/policies.h"
#include "Phantom.Coroutines/suspend_result.h"
#include "Phantom.Coroutines/sync_wait.h"
#include "Phantom.Coroutines/task.h"
#include "lifetime_tracker.h"
#endif

namespace Phantom::Coroutines
{

using namespace std::string_literals;

static_assert(
    default_async_promise_policy == async_promise_policy
    {
        .event_type = Policies::policy_type<async_manual_reset_event<>>{},
    }
);

static_assert(
    default_async_promise_policy + async_promise_policy{} == default_async_promise_policy
);

static_assert(
    async_promise<int>::policy == default_async_promise_policy
);

static_assert(
    async_promise<int, async_promise_policy{}>::policy == default_async_promise_policy
);

TEST(async_promise_test, Set_after_await_causes_await_to_continue)
{
    async_promise<std::wstring> promise;
    suspend_result suspendResult;

    auto future = as_future([&]() -> task<std::wstring>
    {
        co_return co_await(suspendResult << promise);
    });

    promise.emplace(L"hello world"s);
    ASSERT_EQ(future.get(), L"hello world"s);
    ASSERT_EQ(true, suspendResult.did_suspend());
}

TEST(async_promise_test, Set_before_await_causes_await_to_not_suspend)
{
    async_promise<std::wstring> promise;
    std::optional<bool> didSuspend;
    suspend_result suspendResult;

    promise.emplace(L"hello world"s);

    auto future = as_future([&]() -> task<std::wstring>
    {
        co_return co_await(suspendResult << promise);
    });

    ASSERT_EQ(future.get(), L"hello world"s);
    ASSERT_EQ(false, suspendResult.did_suspend());
}


TEST(async_promise_test, Destroy_calls_destructor_of_embedded_value)
{
    lifetime_statistics statistics;
    {
        async_promise<lifetime_tracker> promise;

        promise.emplace(statistics.tracker());
        ASSERT_EQ(1, statistics.instance_count);
    }
    ASSERT_EQ(0, statistics.instance_count);
}

}
