#include <gtest/gtest.h>
import std;
import Phantom.Coroutines;

namespace Phantom::Coroutines
{
namespace Coroutines = ::Phantom::Coroutines;
static_assert(as_awaitable_iterator<Coroutines::async_generator<int>::iterator_type>);
static_assert(can_co_await<decltype(std::declval<Coroutines::async_generator<int>>().begin())>);
static_assert(as_awaitable_iterator<decltype(as_sync_awaitable(std::declval<Coroutines::async_generator<int>>().begin()))>);
static_assert(as_awaitable_async_enumerable<Coroutines::async_generator<int>>);
static_assert(as_awaitable_async_enumerable_of<Coroutines::async_generator<int>, int>);
}
