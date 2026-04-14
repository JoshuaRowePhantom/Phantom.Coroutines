module;

#include <atomic>
#include <concepts>
#include <functional>
#include <type_traits>
#include <utility>

export module Phantom.System.PendingTask;

export import Phantom.Coroutines;

export namespace Phantom
{

class single_pending_task
{
public:
    typedef std::function<Phantom::Coroutines::shared_task<>()> task_generator_type;

private:
    task_generator_type m_taskGenerator;

    static Phantom::Coroutines::shared_task<> make_completed_shared_task()
    {
        co_return;
    }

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

template<
    typename TSequenceNumber = std::uint_fast64_t
>
class encompassing_pending_task
{
private:
    Phantom::Coroutines::async_sequence_barrier<TSequenceNumber> m_sequenceBarrier;
    std::atomic<TSequenceNumber> m_nextSequenceNumber;

    template<
        typename TAwaitable
    > Phantom::Coroutines::task<> run(
        TAwaitable awaitable,
        TSequenceNumber sequenceNumberToWaitFor,
        TSequenceNumber sequenceNumberOfThisOperation
    )
    {
        auto task = Phantom::Coroutines::make_task_wrapper<Phantom::Coroutines::reusable_task>(
            std::move(awaitable));

        co_await task.when_ready();

        co_await m_sequenceBarrier.wait_until_published(
            sequenceNumberToWaitFor
        );

        m_sequenceBarrier.publish(
            sequenceNumberOfThisOperation);

        co_await task;
    }

public:
    encompassing_pending_task()
        :
        m_nextSequenceNumber(0),
        m_sequenceBarrier(0)
    {
    }

    template<
        typename TAwaitable
    >
    Phantom::Coroutines::task<> spawn(
        TAwaitable awaitable)
    {
        auto sequenceNumberToWaitFor = m_nextSequenceNumber.fetch_add(
            1,
            std::memory_order_acq_rel
        );

        auto sequenceNumberOfThisOperation = sequenceNumberToWaitFor + 1;

        return run(
            std::forward<TAwaitable>(awaitable),
            sequenceNumberToWaitFor,
            sequenceNumberOfThisOperation
        );
    }

    Phantom::Coroutines::task<> join()
    {
        co_await m_sequenceBarrier.wait_until_published(
            m_nextSequenceNumber.load(std::memory_order_acquire));
    }
};

}
