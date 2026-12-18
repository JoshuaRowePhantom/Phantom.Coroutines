#include "StandardIncludes.h"
#include "async_test.h"
import Phantom.System.Batching;

static_assert(std::same_as<
    Phantom::System::Coroutines::batching_worker<>,
    Phantom::Coroutines::batching_worker<>>);
static_assert(std::same_as<
    Phantom::System::Coroutines::task<int>,
    Phantom::Coroutines::task<int>>);
static_assert(std::same_as<
    Phantom::System::Coroutines::async_sequence_barrier<std::uint64_t>,
    Phantom::Coroutines::async_sequence_barrier<std::uint64_t>>);
static_assert(std::same_as<
    Phantom::System::Coroutines::async_manual_reset_event<
        Phantom::System::Coroutines::async_manual_reset_event_policy{
            .awaiter_cardinality = Phantom::System::Coroutines::single_awaiter{}}>
        ::continuation_type,
    Phantom::Coroutines::async_manual_reset_event<>::continuation_type>);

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
