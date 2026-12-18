export module Phantom.System.Coroutines;

import std;
export import Phantom.Coroutines;

export namespace Phantom::System::Coroutines
{

namespace Policies = ::Phantom::Coroutines::Policies;

using ::Phantom::Coroutines::awaitable_result_type_t;
using ::Phantom::Coroutines::awaiter_wrapper;
using ::Phantom::Coroutines::is_awaitable;
using ::Phantom::Coroutines::is_scheduler;
using ::Phantom::Coroutines::inline_scheduler;
using ::Phantom::Coroutines::static_thread_pool;
using ::Phantom::Coroutines::suspend_result;
using ::Phantom::Coroutines::sync_wait;
using ::Phantom::Coroutines::make_task;
using ::Phantom::Coroutines::make_shared_task;
using ::Phantom::Coroutines::make_task_wrapper;
using ::Phantom::Coroutines::single_awaiter;
using ::Phantom::Coroutines::multiple_awaiters;
using ::Phantom::Coroutines::async_manual_reset_event_policy;

template<typename Result = void, auto Policy = Policies::unspecified{}>
using task = ::Phantom::Coroutines::task<Result, Policy>;

template<typename Result = void, auto Policy = Policies::unspecified{}>
using reusable_task = ::Phantom::Coroutines::reusable_task<Result, Policy>;

template<typename Result = void, auto Policy = Policies::unspecified{}>
using shared_task = ::Phantom::Coroutines::shared_task<Result, Policy>;

template<typename Result, auto Policy = Policies::unspecified{}>
using async_generator = ::Phantom::Coroutines::async_generator<Result, Policy>;

template<auto Policy = Policies::unspecified{}>
using async_manual_reset_event = ::Phantom::Coroutines::async_manual_reset_event<Policy>;

template<auto Policy = Policies::unspecified{}>
using async_auto_reset_event = ::Phantom::Coroutines::async_auto_reset_event<Policy>;

template<auto Policy = Policies::unspecified{}>
using async_mutex = ::Phantom::Coroutines::async_mutex<Policy>;

template<auto Policy = Policies::unspecified{}>
using async_reader_writer_lock = ::Phantom::Coroutines::async_reader_writer_lock<Policy>;

template<auto Policy = Policies::unspecified{}>
using async_scope = ::Phantom::Coroutines::async_scope<Policy>;

template<typename Value = std::size_t, typename Comparer = std::less<Value>,
    auto Policy = Policies::unspecified{}>
using async_sequence_barrier = ::Phantom::Coroutines::async_sequence_barrier<Value, Comparer, Policy>;

}
