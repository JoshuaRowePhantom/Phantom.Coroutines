#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_LATCH_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_LATCH_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <atomic>
#include <cstddef>
#include "async_manual_reset_event.h"
#include "policies.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_latch_policy =
Policies::is_policy_type<decltype(Policy::event_type)>;

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Event = Policies::unspecified
>
struct async_latch_policy : Policies::policy
{
    Event event_type;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_latch_policy
        {
            .event_type = event_type + other.event_type,
        };
    }

    friend constexpr bool operator==(
        const async_latch_policy& lhs,
        const async_latch_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_latch_policy auto default_async_latch_policy = async_latch_policy
{
    .event_type = Policies::policy_type<async_manual_reset_event<>>{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    auto Policy = Policies::unspecified{}
>
class async_latch : Policies::policy_consumer
{
public:
    static constexpr is_async_latch_policy auto policy = default_async_latch_policy + Policy;

    using event_type = policy_type_t<policy.event_type>;

private:

    std::atomic<std::ptrdiff_t> m_count;
    event_type m_event;

public:
    async_latch(
        std::ptrdiff_t initialCount
    ) : m_count { initialCount }
    {
        if (m_count <= 0)
        {
            m_event.set();
        }
    }

    void count_down(std::ptrdiff_t count = 1)
    {
        if (m_count.fetch_sub(count, std::memory_order_relaxed) <= count)
        {
            m_event.set();
        }
    }

    auto operator co_await() const noexcept
    {
        return get_awaiter(m_event);
    }
};

}
#endif
