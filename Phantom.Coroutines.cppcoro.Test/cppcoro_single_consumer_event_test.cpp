#include "cppcoro/single_consumer_event.hpp"

static_assert(std::same_as<
    ::cppcoro::single_consumer_event,
    ::Phantom::Coroutines::async_manual_reset_event<
        ::Phantom::Coroutines::async_manual_reset_event_policy
        {
            .awaiter_cardinality = ::Phantom::Coroutines::single_awaiter{},
        }
    >>);

static_assert(
    cppcoro::single_consumer_event::policy == Phantom::Coroutines::async_manual_reset_event_policy
    {
        .cancellation = Phantom::Coroutines::await_is_not_cancellable{},
        .awaiter_cardinality = Phantom::Coroutines::single_awaiter{},
        .continuation_type = Phantom::Coroutines::default_continuation_type{},
        .await_result_on_destruction = Phantom::Coroutines::noop_on_destroy{},
    });
