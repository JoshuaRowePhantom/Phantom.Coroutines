#include "async_test.h"
import Phantom.System.Coroutines;

namespace Phantom::Test
{
void ExecuteTest(
    ::Phantom::System::Coroutines::reusable_task<> testTask)
{
    // Create a thread pool to ensure that if the test itself does any threading, we
    // return control back to this thread pool.
    ::Phantom::System::Coroutines::static_thread_pool threadPool(1);

    auto runTestBody = [&]() -> Phantom::System::Coroutines::reusable_task<>
    {
        co_await testTask.when_ready();
        co_await threadPool.schedule();
        co_await testTask;
    };

    ::Phantom::System::Coroutines::sync_wait(runTestBody());
}

}