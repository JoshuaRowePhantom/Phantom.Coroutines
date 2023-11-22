#pragma once

#include <concepts>
#include "Phantom.System/async_utility.h"
#include "Phantom.Coroutines/async_sequence_barrier.h"
#include "Phantom.Coroutines/async_scope.h"
#include "Phantom.Coroutines/awaiter_wrapper.h"

namespace Phantom::Coroutines
{

// This class ensures a single copy of a task is running at a time,
// batching calls to request() and request_and_wait().
template<
    typename SequenceBarrier = async_sequence_barrier<>,
    typename Task = task<>,
    typename AsyncScope = async_scope<>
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

    // Request that the run() loop runs again.
    // Returns the value that must be waited for in m_completed
    // to find out that the loop has completed.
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

        do
        {
            value = co_await state->m_requested.wait_until_published(value + 1);

            if (value != join_value)
            {
                co_await as_awaitable(taskGenerator());
            }

            state->m_completed.publish(value);
        } while (value != join_value);
    }

    using completed_awaiter_type = decltype(m_state->m_completed.wait_until_published({}));
    
    struct [[nodiscard]] awaiter :
        public awaiter_wrapper<completed_awaiter_type>
    {
        awaiter(
            batching_worker& worker,
            value_type completedValue
        ) :
            awaiter_wrapper<completed_awaiter_type>(
                [&]{ return worker.m_state->m_completed.wait_until_published(completedValue); }
            )
        {}

        bool await_resume()
        {
            return awaiter_wrapper<completed_awaiter_type>::awaiter().await_resume() != join_value;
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

    // Request to run the task and wait for it to complete.
    // The return value is true() if the task was run,
    // false() if the task was cancelled due to a join().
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