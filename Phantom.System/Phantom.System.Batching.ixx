export module Phantom.System.Batching;

import std;
export import Phantom.System.Coroutines;
import Phantom.System.Async;

export namespace Phantom::Coroutines
{

template<
    typename SequenceBarrier = ::Phantom::System::Coroutines::async_sequence_barrier<>,
    typename Task = ::Phantom::System::Coroutines::task<>,
    typename AsyncScope = ::Phantom::System::Coroutines::async_scope<>
>
class batching_worker
{
    using value_type = typename SequenceBarrier::value_type;
    static constexpr value_type join_value = std::numeric_limits<value_type>::max();

    struct state
    {
        SequenceBarrier m_requested;
        SequenceBarrier m_completed;
        AsyncScope m_runScope;
    };

    std::shared_ptr<state> m_state = std::make_shared<state>();

    auto request_internal()
    {
        auto nextRequestedValue = m_state->m_requested.last_published() + 1;
        m_state->m_requested.publish(nextRequestedValue);
        return nextRequestedValue;
    }

    template<
        std::invocable<> TaskGenerator
    >
    static Task run(
        TaskGenerator&& taskGeneratorArg,
        std::shared_ptr<state> state)
    {
        decltype(auto) taskGenerator = std::unwrap_reference_t<TaskGenerator>(taskGeneratorArg);

        auto value = typename SequenceBarrier::value_type{};

        while (true)
        {
            value = co_await state->m_requested.wait_until_published(value + 1);

            if (value == join_value)
            {
                co_return;
            }

            co_await ::Phantom::as_awaitable(taskGenerator());
            state->m_completed.publish(value);
        }
    }

    using completed_awaiter_type = decltype(m_state->m_completed.wait_until_published({}));

    struct [[nodiscard]] awaiter
        : public ::Phantom::System::Coroutines::awaiter_wrapper<completed_awaiter_type>
    {
        awaiter(
            batching_worker& worker,
            value_type completedValue)
            : ::Phantom::System::Coroutines::awaiter_wrapper<completed_awaiter_type>(
                [&]
                {
                    return worker.m_state->m_completed.wait_until_published(completedValue);
                })
        {
        }

        void await_resume()
        {
            ::Phantom::System::Coroutines::awaiter_wrapper<completed_awaiter_type>::awaiter().await_resume();
        }
    };

public:
    batching_worker(
        auto&& taskGenerator)
    {
        m_state->m_requested.publish({});
        m_state->m_runScope.spawn(
            run(
                std::forward<decltype(taskGenerator)>(taskGenerator),
                m_state));
    }

    ~batching_worker()
    {
        m_state->m_requested.publish(join_value);
    }

    auto request()
    {
        request_internal();
    }

    auto request_and_wait()
    {
        auto nextRequestedValue = request_internal();
        return awaiter{ *this, nextRequestedValue };
    }

    auto join()
    {
        m_state->m_requested.publish(join_value);
        return m_state->m_runScope.join();
    }
};

}

export namespace Phantom::System::Coroutines
{

template<
    typename SequenceBarrier = async_sequence_barrier<>,
    typename Task = task<>,
    typename AsyncScope = async_scope<>
>
using batching_worker = ::Phantom::Coroutines::batching_worker<SequenceBarrier, Task, AsyncScope>;

}
