module;
#include <assert.h>
#include "Phantom.Coroutines/detail/config_macros.h"
export module Phantom.Coroutines.async_promise;
import std;
import Phantom.Coroutines.async_manual_reset_event;
import Phantom.Coroutines.awaiter_wrapper;
import Phantom.Coroutines.immovable_object;
import Phantom.Coroutines.policies;
import Phantom.Coroutines.storage_for;
import Phantom.Coroutines.type_traits;
#include "Phantom.Coroutines/async_promise.h"
