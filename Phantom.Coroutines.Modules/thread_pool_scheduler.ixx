module;
#include <assert.h>
#include "Phantom.Coroutines/detail/config_macros.h"
export module Phantom.Coroutines.thread_pool_scheduler;
import std;
import Phantom.Coroutines.coroutine;
import Phantom.Coroutines.policies;
import Phantom.Coroutines.read_copy_update;
import Phantom.Coroutines.scheduler;
import Phantom.Coroutines.task;
import Phantom.Coroutines.type_traits;
#include "Phantom.Coroutines/thread_pool_scheduler.h"
