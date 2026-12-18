module Phantom.System.SinglePendingTask;

import std;

namespace Phantom
{

System::Coroutines::shared_task<> single_pending_task::delayed_run_next_task()
{
    {
        auto lock = co_await m_mutex.scoped_lock_async();
        m_lastTask = m_nextTask;
        m_nextTask = delayed_run_next_task();
    }

    co_await m_taskGenerator().when_ready();
}

System::Coroutines::task<> single_pending_task::spawn()
{
    System::Coroutines::shared_task<> lastTask;
    System::Coroutines::shared_task<> nextTask;

    {
        auto lock = co_await m_mutex.scoped_lock_async();
        lastTask = m_lastTask;
        nextTask = m_nextTask;
    }

    co_await lastTask.when_ready();
    co_await nextTask.when_ready();
}

System::Coroutines::task<> single_pending_task::join()
{
    auto lock = co_await m_mutex.scoped_lock_async();
    co_await m_lastTask.when_ready();
}

}
