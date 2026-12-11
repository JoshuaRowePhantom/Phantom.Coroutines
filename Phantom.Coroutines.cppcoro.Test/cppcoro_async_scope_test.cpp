#include "cppcoro/async_scope.hpp"

static_assert(std::same_as<
    cppcoro::async_scope, 
    Phantom::Coroutines::async_scope<>>);

static_assert(
    cppcoro::async_scope::policy == Phantom::Coroutines::async_scope_policy
    {
        .cancellation = Phantom::Coroutines::await_is_not_cancellable{},
        .continuation_type = Phantom::Coroutines::default_continuation_type{},
        .awaiter_cardinality = Phantom::Coroutines::single_awaiter{},
        .await_result_on_destruction = Phantom::Coroutines::fail_on_destroy_with_awaiters{},
        .use_after_join = Phantom::Coroutines::fail_on_use_after_join{},
    });
