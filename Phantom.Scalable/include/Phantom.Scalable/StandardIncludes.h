#pragma once

#include <cppcoro/async_auto_reset_event.hpp>
#include <cppcoro/async_generator.hpp>
#include <cppcoro/async_manual_reset_event.hpp>
#include <cppcoro/async_mutex.hpp>
#include <cppcoro/async_scope.hpp>
#include <cppcoro/shared_task.hpp>
#include <cppcoro/task.hpp>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <stop_token>
#include <type_traits>

namespace Phantom::Scalable
{
using cppcoro::async_auto_reset_event;
using cppcoro::async_generator;
using cppcoro::async_manual_reset_event;
using cppcoro::async_mutex;
using cppcoro::async_mutex_lock;
using cppcoro::async_scope;
using cppcoro::shared_task;
using cppcoro::task;
using std::stop_token;
using std::stop_callback;
using std::shared_ptr;
using std::unique_ptr;
using buffer = std::span<std::byte>;
using steady_time_point = std::chrono::time_point<std::chrono::steady_clock>;
using std::chrono::milliseconds;
using std::function;

}
