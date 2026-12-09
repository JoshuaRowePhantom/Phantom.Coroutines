#include "cppcoro/async_manual_reset_event.hpp"

static_assert(std::same_as<
    cppcoro::async_manual_reset_event, 
    Phantom::Coroutines::async_manual_reset_event<
    async_manual_reset_event_policy
    {
        .cancellation = await_is_not_cancellable{},
        .awaiter_cardinality = multiple_awaiters{},
        .continuation_type = default_continuation_type{},
        .await_result_on_destruction = noop_on_destroy{},
    }>);
