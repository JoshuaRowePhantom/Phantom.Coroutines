export module Phantom.System.SinglePendingTask;

import std;
export import Phantom.System.Coroutines;
import Phantom.System.Async;

export namespace Phantom
{

class single_pending_task
{
public:
    typedef std::function<Phantom::System::Coroutines::shared_task<>()> task_generator_type;

private:
    task_generator_type m_taskGenerator;

    Phantom::System::Coroutines::async_mutex<> m_mutex;
    Phantom::System::Coroutines::shared_task<> m_lastTask;
    Phantom::System::Coroutines::shared_task<> m_nextTask;

    Phantom::System::Coroutines::shared_task<> delayed_run_next_task();

public:

    template<
        typename TTaskGenerator
    >
        requires
        (!std::same_as<std::decay_t<TTaskGenerator>, single_pending_task>)
        && std::invocable<TTaskGenerator&>
        && Phantom::System::Coroutines::is_awaitable<std::invoke_result_t<TTaskGenerator&>>
    single_pending_task(
        TTaskGenerator&& taskGenerator
    ) :
        m_taskGenerator(
            [taskGenerator = std::forward<TTaskGenerator>(taskGenerator)]() mutable -> Phantom::System::Coroutines::shared_task<>
            {
                return Phantom::System::Coroutines::make_shared_task(
                    taskGenerator());
            }),
        m_lastTask(make_completed_shared_task()),
        m_nextTask(delayed_run_next_task())
    {
    }

    Phantom::System::Coroutines::task<> spawn();

    Phantom::System::Coroutines::task<> join();
};

}
