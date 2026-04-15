cmake_minimum_required (VERSION 3.24)

add_library (
    Phantom.System
    STATIC
    "async_value_source.h"
    "concepts.h" 
    "crc32.h" 
    "empty.cpp"
    "encompassing_pending_task.h"
    "functional.h"
    "hash.h"
    "lifetime_tracker.h" 
    "pooled_ptr.h" 
    "put_back.h"
    "scope.h"
    "service_provider.h"
    "single_pending_task.h"
    "stable_random.h"
     
      
    "utility.h" 
)

target_sources(
    Phantom.System
    PUBLIC
    FILE_SET CXX_MODULES
    TYPE CXX_MODULES
    FILES
    "Phantom.System.Async.ixx"
    "Phantom.System.AsyncMerge.ixx"
    "Phantom.System.AsyncLocking.ixx"
    "Phantom.System.Batching.ixx"
    "Phantom.System.PendingTask.ixx"
    "Phantom.System.Scope.ixx"
)

target_link_libraries(
    Phantom.System
    Phantom.Coroutines.Modules
)

target_include_directories(
    Phantom.System
    PUBLIC
    ..
)
