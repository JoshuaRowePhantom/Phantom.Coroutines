module;

#include <concepts>
#include <functional>
#include <type_traits>
#include <utility>

export module Phantom.System.SinglePendingTask;

import Phantom.Coroutines;
import Phantom.System.Async;

export namespace Phantom
{

class single_pending_task
{
public:
    typedef std::function<Phantom::Coroutines::shared_task<>()> task_generator_type;

private:
    task_generator_type m_taskGenerator;

    Phantom::Coroutines::async_mutex<> m_mutex;
    Phantom::Coroutines::shared_task<> m_lastTask;
    Phantom::Coroutines::shared_task<> m_nextTask;

    Phantom::Coroutines::shared_task<> delayed_run_next_task()
    {
        {
            auto lock = co_await m_mutex.scoped_lock_async();
            m_lastTask = m_nextTask;
            m_nextTask = delayed_run_next_task();
        }

        co_await m_taskGenerator().when_ready();
    }

public:

    template<
        typename TTaskGenerator
    >
        requires
        (!std::same_as<std::decay_t<TTaskGenerator>, single_pending_task>)
        && std::invocable<TTaskGenerator&>
        && Phantom::Coroutines::is_awaitable<std::invoke_result_t<TTaskGenerator&>>
    single_pending_task(
        TTaskGenerator&& taskGenerator
    ) :
        m_taskGenerator(
            [taskGenerator = std::forward<TTaskGenerator>(taskGenerator)]() mutable -> Phantom::Coroutines::shared_task<>
            {
                return Phantom::Coroutines::make_shared_task(
                    taskGenerator());
            }),
        m_lastTask(make_completed_shared_task()),
        m_nextTask(delayed_run_next_task())
    {
    }

    Phantom::Coroutines::task<> spawn()
    {
        Phantom::Coroutines::shared_task<> lastTask;
        Phantom::Coroutines::shared_task<> nextTask;

        {
            auto lock = co_await m_mutex.scoped_lock_async();
            lastTask = m_lastTask;
            nextTask = m_nextTask;
        }

        co_await lastTask.when_ready();
        co_await nextTask.when_ready();
    }

    Phantom::Coroutines::task<> join()
    {
        auto lock = co_await m_mutex.scoped_lock_async();
        co_await m_lastTask.when_ready();
    }
};

}
