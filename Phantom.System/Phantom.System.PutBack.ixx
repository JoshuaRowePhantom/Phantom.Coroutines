module;

#include <type_traits>
#include <utility>

export module Phantom.System.PutBack;

export namespace Phantom
{

template<
    typename T1,
    typename T2
> void put_back(
    const T1&,
    const T2&
)
{
}

template<
    typename T1,
    typename T2
> void put_back(
    T1&,
    T2&&
)
{
}

template<
    typename T1,
    typename T2,
    typename enabled = typename std::enable_if<std::is_assignable_v<T1, T2>>::type
> T1& put_back(
    T1&& destination,
    T2&& source
)
{
    return destination = std::forward<T2>(source);
}

}
