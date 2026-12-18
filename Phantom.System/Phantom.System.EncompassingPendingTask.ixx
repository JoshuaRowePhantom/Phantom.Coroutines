export module Phantom.System.EncompassingPendingTask;

import std;
export import Phantom.System.Coroutines;

export namespace Phantom
{

template<
    typename TSequenceNumber = std::uint_fast64_t
>
class encompassing_pending_task
{
private:
    Phantom::System::Coroutines::async_sequence_barrier<TSequenceNumber> m_sequenceBarrier;
    std::atomic<TSequenceNumber> m_nextSequenceNumber;

    template<
        typename TAwaitable
    > Phantom::System::Coroutines::task<> run(
        TAwaitable awaitable,
        TSequenceNumber sequenceNumberToWaitFor,
        TSequenceNumber sequenceNumberOfThisOperation
    )
    {
        auto task = Phantom::System::Coroutines::make_task_wrapper<Phantom::System::Coroutines::reusable_task>(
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
    Phantom::System::Coroutines::task<> spawn(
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

    Phantom::System::Coroutines::task<> join()
    {
        co_await m_sequenceBarrier.wait_until_published(
            m_nextSequenceNumber.load(std::memory_order_acquire));
    }
};

}
