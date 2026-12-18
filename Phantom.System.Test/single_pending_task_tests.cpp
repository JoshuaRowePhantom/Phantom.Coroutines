#include "StandardIncludes.h"
import Phantom.System.Async;
import Phantom.System.SinglePendingTask;
import Phantom.System.Coroutines;

namespace Phantom
{

TEST(single_pending_task_tests, join_on_not_spawned_returns_right_away)
{
    run_async([]() -> Phantom::Coroutines::task<>
    {
        int taskGeneratorCalledCount = 0;
        single_pending_task task([&]() -> Phantom::Coroutines::task<>
        {
            ++taskGeneratorCalledCount;
            co_return;
        });

        co_await task.join();
        EXPECT_EQ(0, taskGeneratorCalledCount);
    });
}

TEST(single_pending_task_tests, spawn_queues_multiple_task_runs)
{
    run_async([]() -> Phantom::Coroutines::task<>
    {
        int taskGeneratorCalledCount = 0;
        int taskExecutionCalledCount = 0;

        Phantom::Coroutines::async_auto_reset_event<> proceedEvent;
        Phantom::Coroutines::async_scope<> asyncScope;

        auto taskRunner = [&]() -> Phantom::Coroutines::task<>
        {
            ++taskExecutionCalledCount;
            co_await proceedEvent;
        };

        single_pending_task task([&]() -> Phantom::Coroutines::task<>
        {
            ++taskGeneratorCalledCount;
            return taskRunner();
        });

        EXPECT_EQ(0, taskGeneratorCalledCount);

        auto task1 = Phantom::Coroutines::make_shared_task(
            task.spawn());
        asyncScope.spawn(task1);

        EXPECT_EQ(1, taskGeneratorCalledCount);
        EXPECT_EQ(1, taskExecutionCalledCount);

        auto task2 = Phantom::Coroutines::make_shared_task(
            task.spawn());

        asyncScope.spawn(task2);

        auto task3 = Phantom::Coroutines::make_shared_task(
            task.spawn());

        asyncScope.spawn(task3);

        EXPECT_EQ(1, taskGeneratorCalledCount);
        EXPECT_EQ(1, taskExecutionCalledCount);

        proceedEvent.set();

        co_await task1;

        EXPECT_EQ(2, taskGeneratorCalledCount);
        EXPECT_EQ(2, taskExecutionCalledCount);

        proceedEvent.set();
        co_await task2;
        co_await task3;

        co_await task.join();
        EXPECT_EQ(2, taskGeneratorCalledCount);
        EXPECT_EQ(2, taskExecutionCalledCount);

        co_await asyncScope.join();
    });
}
}
