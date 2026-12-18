export module Phantom.Coroutines.async_algorithms;

import std;
export import Phantom.Coroutines.as_awaitable;
import Phantom.Coroutines.task;
import Phantom.Coroutines.sync_wait;
import Phantom.Coroutines.type_traits;

namespace Phantom::Coroutines
{
export template<typename Iterator, typename Key, typename Comparer>
task<Iterator> async_lower_bound(
    Iterator first, Iterator last, const Key& value, Comparer lessThanComparer)
{
    auto count = co_await as_awaitable(last - first);
    while (count > 0)
    {
        auto iterator = first;
        auto step = count / 2;
        co_await as_awaitable(iterator += step);
        auto isLessThan = co_await as_awaitable(lessThanComparer(
            co_await as_awaitable(co_await as_awaitable(*iterator)), value));
        if (isLessThan)
        {
            first = co_await as_awaitable(++iterator);
            count -= step + 1;
        }
        else
        {
            count = step;
        }
    }
    co_return first;
}

export template<typename Iterator, typename Key, typename Comparer>
task<Iterator> async_upper_bound(
    Iterator first, Iterator last, const Key& value, Comparer lessThanComparer)
{
    auto count = co_await as_awaitable(last - first);
    while (count > 0)
    {
        auto iterator = first;
        auto step = count / 2;
        co_await as_awaitable(iterator += step);
        auto isLessThan = co_await as_awaitable(lessThanComparer(
            value, co_await as_awaitable(co_await as_awaitable(*iterator))));
        if (!isLessThan)
        {
            first = co_await as_awaitable(++iterator);
            count -= step + 1;
        }
        else
        {
            count = step;
        }
    }
    co_return first;
}

export template<typename Awaitable>
auto as_sync_awaitable(Awaitable&& awaitable)
{
    return sync_wait(as_awaitable(std::forward<Awaitable>(awaitable)));
}

export template<typename Iterator>
concept as_awaitable_iterator = requires(Iterator iterator)
{
    { ++iterator } -> is_awaitable;
    { iterator == iterator } -> std::convertible_to<bool>;
    { iterator != iterator } -> std::convertible_to<bool>;
};

export template<typename Collection>
concept as_awaitable_async_enumerable = requires(Collection collection)
{
    { as_sync_awaitable(collection.begin()) } -> as_awaitable_iterator;
    { collection.end() };
};

export template<typename Iterator, typename Value>
concept as_awaitable_iterator_of = as_awaitable_iterator<Iterator> &&
requires(Iterator iterator)
{
    { *iterator } -> std::convertible_to<Value>;
};

export template<typename Collection, typename Value>
concept as_awaitable_async_enumerable_of = as_awaitable_async_enumerable<Collection> &&
requires(Collection collection)
{
    { as_sync_awaitable(collection.begin()) } -> as_awaitable_iterator_of<Value>;
};

export template<as_awaitable_iterator Iterator>
task<> async_skip(Iterator begin, Iterator end)
{
    while (begin != end)
    {
        co_await as_awaitable(++begin);
    }
}
}
