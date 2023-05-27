#pragma once

#include "StandardIncludes.h"
#include <any>
#include <coroutine>
#include <cppcoro/async_scope.hpp>
#include <cppcoro/async_manual_reset_event.hpp>
#include <cppcoro/shared_task.hpp>
#include <cppcoro/sync_wait.hpp>
#include <cppcoro/task.hpp>

namespace Phantom::Scalable
{

class Scheduler
{
public:
    static task<> sleep(
        milliseconds,
        stop_token
    );
    
    static task<> schedule(stop_token);
    static steady_time_point steady_now() noexcept;
};

template<
    typename TScheduler
> class DefaultScheduler
    :
    public Scheduler
{
    TScheduler m_scheduler;
    typedef decltype(m_scheduler.schedule()) underlying_schedule_operation;

public:
    template<
        typename ... TArgs
    >
        DefaultScheduler(
            TArgs&& ... args
        ) : m_scheduler(std::forward<TArgs>(args)...)
    {}

    virtual std::any create_schedule_operation_value(
    ) override
    {
        return m_scheduler.schedule();
    }

    virtual bool await_ready(
        std::any* value
    ) noexcept override
    {
        return std::any_cast<underlying_schedule_operation>(value)->await_ready();
    }

    virtual void await_suspend(
        std::any* value,
        std::coroutine_handle<> awaitingCoroutine
    ) noexcept override
    {
        return std::any_cast<underlying_schedule_operation>(value)->await_suspend(
            awaitingCoroutine);
    }

    virtual void await_resume(
        std::any* value
    ) noexcept override
    {
        return std::any_cast<underlying_schedule_operation>(value)->await_resume();
    }
};

task<> ExecuteDistributedProbabilityTask(
    stop_token,
    // The amount of time between freshness checks when the task is executing correctly.
    milliseconds freshnessCheckInterval,
    // The amount of time between freshness checks when the task is not executing correctly.
    milliseconds refreshDuration,
    // Get the number of refreshes that have occurred since the last freshness check.
    function<task<size_t>()> freshnessCheck,
    // Perform a refresh
    function<task<>()> refresher
);

}
