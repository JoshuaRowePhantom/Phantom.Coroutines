module;
#include <assert.h>
#include "Phantom.Coroutines/detail/config_macros.h"
export module Phantom.Coroutines.read_copy_update;
import std;
import Phantom.Coroutines.assert_same_thread;
import Phantom.Coroutines.atomic_shared_ptr;
import Phantom.Coroutines.immovable_object;
import Phantom.Coroutines.nonatomic_shared_ptr;
import Phantom.Coroutines.scope_guard;
import Phantom.Coroutines.thread_local_storage;
#include "Phantom.Coroutines/read_copy_update.h"
