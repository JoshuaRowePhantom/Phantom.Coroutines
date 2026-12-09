#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <utility>
#include "detail/config_macros.h"
#include "detail/immovable_object.h"
#include "detail/storage_for.h"
#include "awaiter_wrapper.h"
#include "async_manual_reset_event.h"
#include "policies.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename EventType = Policies::unspecified
>
struct async_promise_policy : Policies::policy
{
    EventType event_type;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_promise_policy
        {
            .event_type = event_type + other.event_type,
        };
    }

    friend constexpr bool operator==(
        const async_promise_policy& lhs,
        const async_promise_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Policy
>
concept is_async_promise_policy =
    Policies::is_policy_type<decltype(Policy::event_type)>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_promise_policy auto default_async_promise_policy = async_promise_policy
{
    .event_type = Policies::policy_type<async_manual_reset_event<>>{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Value,
    auto Policy = Policies::unspecified{}
> class async_promise :
    Policies::policy_consumer,
    detail::storage_for<Value>
{
public:
    static constexpr is_async_promise_policy auto policy = default_async_promise_policy + Policy;
    using event_type = policy_type_t<policy.event_type>;

    event_type m_event;

    using event_awaiter_type = awaiter_type<event_type>;

    struct awaiter_key {};

    class awaiter
        :
    public awaiter_wrapper<event_type&>
    {
        async_promise& m_promise;

    public:
        awaiter(
            async_promise& promise,
            awaiter_key = {}
        ) :
            m_promise(promise),
            awaiter_wrapper<event_type&>{ [&]() -> decltype(auto) { return (promise.async_promise::m_event); } }
        {}

        Value& await_resume() const noexcept
        {
            return m_promise.async_promise::template as<Value>();
        }
    };

public:
    async_promise()
    {}

    template<
        typename... Args
    > async_promise(
        Args&&... args
    )
    {
        emplace(
            std::forward<Args>(args)...
        );
    }

    ~async_promise()
    {
        if (m_event.is_set())
        {
            this->template destroy<Value>();
        }
    }

    awaiter operator co_await(
        this auto& self
        ) noexcept
    {
        return awaiter{ self };
    }

    template<
        typename ... Args
    > Value& emplace(
        this auto& self,
        Args&&... args
    )
    {
        assert(!self.async_promise::m_event.is_set());

        auto& result = self.async_promise::storage_for::template emplace<Value>(
            std::forward<Args>(args)...
        );

        self.async_promise::m_event.set();

        return result;
    }
};

} // namespace Phantom::Coroutines
