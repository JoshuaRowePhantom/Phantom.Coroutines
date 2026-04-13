#pragma once

#include <concepts>
#include <functional>
#include <type_traits>
#include <utility>
#include "async_utility.h"
import Phantom.Coroutines;

namespace Phantom
{
// This class ensures that there is a maximum of one running
// invocation of a task, and coalesces new requests to run
// the task into a single request.
// The intent is that each task invocation completely
// consumes some state, with spawn() indicating that there
// is potentially more state to consume in the next invocation,
// so that a new invocation should be started after the
// current one has completed.  Multiple calls to spawn()
// before the current one has completed will result in
// only a single invocation, as that invocation will
// consume all the new state.
class single_pending_task
{
public:
    typedef std::function<Coroutines::shared_task<>()> task_generator_type;

private:
    task_generator_type m_taskGenerator;
    
    Coroutines::async_mutex<> m_mutex;
    Coroutines::shared_task<> m_lastTask;
    Coroutines::shared_task<> m_nextTask;

    Coroutines::shared_task<> delayed_run_next_task()
    {
        {
            auto lock = co_await m_mutex.scoped_lock_async();
            m_lastTask = m_nextTask;
            m_nextTask = delayed_run_next_task();
        }
        
        co_await m_taskGenerator();
    }

public:

    template<
        typename TTaskGenerator
    >
        requires
        (!std::same_as<std::decay_t<TTaskGenerator>, single_pending_task>)
        && std::invocable<TTaskGenerator&>
        && Coroutines::is_awaitable<std::invoke_result_t<TTaskGenerator&>>
    single_pending_task(
        TTaskGenerator&& taskGenerator
    ) :
        m_taskGenerator(
            [taskGenerator = std::forward<TTaskGenerator>(taskGenerator)]() mutable -> Coroutines::shared_task<>
            {
                return Coroutines::make_task_wrapper<Coroutines::shared_task>(
                    taskGenerator());
            }),
        m_lastTask(make_completed_shared_task()),
        m_nextTask(delayed_run_next_task())
    {
    }

    Coroutines::task<> spawn()
    {
        Coroutines::shared_task<> lastTask;
        Coroutines::shared_task<> nextTask;

        {
            auto lock = co_await m_mutex.scoped_lock_async();
            lastTask = m_lastTask;
            nextTask = m_nextTask;
        }

        co_await lastTask.when_ready();
        co_await nextTask;
    }

    Coroutines::task<> join()
    {
        auto lock = co_await m_mutex.scoped_lock_async();
        co_await m_lastTask;
    }
};

}
