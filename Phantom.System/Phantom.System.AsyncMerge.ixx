module;

#include <exception>
#include <functional>
#include <queue>
#include <utility>
#include <vector>

export module Phantom.System.AsyncMerge;

export import Phantom.Coroutines;
import Phantom.System.Async;

export namespace Phantom
{

template<
    typename TItem,
    typename TBeginIterator,
    typename TEndIterator,
    typename TComparer = std::less<TItem>
>
::Phantom::Coroutines::async_generator<TItem> merge_sorted_generators(
    TBeginIterator beginIterator,
    TEndIterator endIterator,
    TComparer comparer = TComparer())
{
    using generator_type = std::decay_t<decltype(*beginIterator)>;
    using iterator_type = ::Phantom::Coroutines::awaitable_result_type_t<decltype(std::declval<generator_type>().begin())>;

    struct entry
    {
        iterator_type* iterator;
        size_t generatorIndex;
    };

    auto entryComparer = [&](
        const entry& left,
        const entry& right)
    {
        return comparer(
            **right.iterator,
            **left.iterator);
    };

    std::priority_queue<entry, std::vector<entry>, decltype(entryComparer)> entries(entryComparer);

    std::vector<generator_type> generators;
    while (beginIterator != endIterator)
    {
        generators.emplace_back(std::move(*beginIterator));
        ++beginIterator;
    }

    std::vector<iterator_type> iterators;
    iterators.reserve(generators.size());

    for (size_t generatorIndex = 0; generatorIndex < generators.size(); generatorIndex++)
    {
        iterators.emplace_back(co_await generators[generatorIndex].begin());
        if (iterators[generatorIndex] != generators[generatorIndex].end())
        {
            entries.push(entry
                {
                    &iterators.back(),
                    generatorIndex
                });
        }
    }

    while (entries.size())
    {
        auto next = entries.top();
        entries.pop();

        co_yield **next.iterator;

        co_await ++(*next.iterator);

        if (*next.iterator != generators[next.generatorIndex].end())
        {
            entries.push(next);
        }
    }
}

}
