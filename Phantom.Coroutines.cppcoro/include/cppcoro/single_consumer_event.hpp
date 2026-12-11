#ifndef PHANTOM_COROUTINES_INCLUDE_CORO_SINGLE_CONSUMER_EVENT_HPP
#define PHANTOM_COROUTINES_INCLUDE_CORO_SINGLE_CONSUMER_EVENT_HPP

#include "Phantom.Coroutines/async_manual_reset_event.h"

namespace cppcoro
{
using single_consumer_event = ::Phantom::Coroutines::async_manual_reset_event<
    ::Phantom::Coroutines::async_manual_reset_event_policy
    {
        .awaiter_cardinality = ::Phantom::Coroutines::single_awaiter{},
    }
>;
}
#endif
