module;
#include "Phantom.Coroutines/detail/config_macros.h"
export module Phantom.Coroutines.extensible_promise;
import std;
import Phantom.Coroutines.coroutine;
import Phantom.Coroutines.scope_guard;
import Phantom.Coroutines.type_traits;
#include "Phantom.Coroutines/extensible_promise.h"
#include "Phantom.Coroutines/awaiter_wrapper.h"
