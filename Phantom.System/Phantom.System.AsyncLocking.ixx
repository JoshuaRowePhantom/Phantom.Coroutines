export module Phantom.System.AsyncLocking;

import std;
export import Phantom.System.Coroutines;

export namespace Phantom
{

using async_reader_writer_lock = ::Phantom::System::Coroutines::async_reader_writer_lock<>;

template<
    std::invocable<bool> TLambda,
    template<typename> typename Task = ::Phantom::System::Coroutines::task
>
Task<void> execute_conditional_read_unlikely_write_operation(
    auto& reader_writer_lock,
    ::Phantom::System::Coroutines::is_scheduler auto& scheduler,
    TLambda lambda)
{
    while (true)
    {
        {
            ::Phantom::System::Coroutines::suspend_result suspendResult;
            auto readlock = co_await (suspendResult << reader_writer_lock.reader().scoped_lock_async());
            if (suspendResult.did_suspend())
            {
                co_await scheduler.schedule();
            }

            if (co_await lambda(false))
            {
                co_return;
            }
        }

        {
            ::Phantom::System::Coroutines::suspend_result suspendResult;
            auto writeLock = co_await (suspendResult << reader_writer_lock.writer().scoped_lock_async());
            if (suspendResult.did_suspend())
            {
                co_await scheduler.schedule();
            }

            if (co_await lambda(true))
            {
                co_return;
            }
        }
    }
}

template<
    std::invocable<bool> TReadLambda,
    std::invocable TWriteLambda,
    template<typename> typename Task = ::Phantom::System::Coroutines::task
>
Task<void> execute_conditional_read_unlikely_write_operation(
    auto& reader_writer_lock,
    ::Phantom::System::Coroutines::is_scheduler auto& scheduler,
    TReadLambda&& readLambda,
    TWriteLambda&& writeLambda)
{
    return execute_conditional_read_unlikely_write_operation(
        reader_writer_lock,
        scheduler,
        [
            readLambda = std::forward<TReadLambda>(readLambda),
            writeLambda = std::forward<TWriteLambda>(writeLambda)
        ](bool hasWriteLock) -> Task<bool>
        {
            if (!co_await readLambda(hasWriteLock))
            {
                if (!hasWriteLock)
                {
                    co_return false;
                }

                co_await writeLambda();
                co_return true;
            }

            co_return true;
        });
}

}
