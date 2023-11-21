#include "StandardIncludes.h"
#include "async_test.h"
#include "Phantom.Coroutines/async_auto_reset_event.h"
#include "Phantom.System/batching_worker.h"

namespace Phantom::Coroutines
{
ASYNC_TEST(batching_worker_tests, batching_worker_runs_one_at_a_time_until_joined)
{
    async_scope<> asyncScope;
    async_auto_reset_event<> workerSignal;
    size_t pendingWorkers = 0;
    size_t invocationCount = 0;
    size_t completedWaitCount = 0;

    batching_worker<> worker
    {
        [&]() -> task<>
        {
            pendingWorkers++;
            co_await workerSignal;
            EXPECT_EQ(pendingWorkers, 1);
            pendingWorkers--;
        }
    };

    auto requestAndWait = [&](bool& completed) -> task<>
        {
            co_await worker.request_and_wait();
            ++completedWaitCount;
            completed = true;
        };

    bool completed1 = false;
    bool completed2 = false;
    bool completed3 = false;

    // This one will start immediately.
    asyncScope.spawn(requestAndWait(completed1));
    // This one will be pending.
    asyncScope.spawn(requestAndWait(completed2));
    // This one will be pending.
    asyncScope.spawn(requestAndWait(completed3));

    EXPECT_EQ(pendingWorkers, 1);
    EXPECT_EQ(completedWaitCount, 0);
    EXPECT_EQ(completed1, false);
    EXPECT_EQ(completed2, false);
    EXPECT_EQ(completed3, false);

    workerSignal.set();
    EXPECT_EQ(pendingWorkers, 1);
    EXPECT_EQ(completedWaitCount, 1);
    EXPECT_EQ(completed1, true);
    EXPECT_EQ(completed2, false);
    EXPECT_EQ(completed3, false);
    
    workerSignal.set();
    EXPECT_EQ(pendingWorkers, 0);
    EXPECT_EQ(completedWaitCount, 3);
    EXPECT_EQ(completed1, true);
    EXPECT_EQ(completed2, true);
    EXPECT_EQ(completed3, true);

    co_await asyncScope.join();
}

}