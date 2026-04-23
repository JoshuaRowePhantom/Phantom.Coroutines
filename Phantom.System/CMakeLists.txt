cmake_minimum_required (VERSION 3.24)

add_library (
    Phantom.System
    STATIC
    "empty.cpp"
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
    "Phantom.System.AsyncValueSource.ixx"
    "Phantom.System.Atomic.ixx"
    "Phantom.System.Batching.ixx"
    "Phantom.System.Concepts.ixx"
    "Phantom.System.Crc32.ixx"
    "Phantom.System.EncompassingPendingTask.ixx"
    "Phantom.System.Functional.ixx"
    "Phantom.System.Hash.ixx"
    "Phantom.System.LifetimeTracker.ixx"
    "Phantom.System.PooledPtr.ixx"
    "Phantom.System.PutBack.ixx"
    "Phantom.System.Scope.ixx"
    "Phantom.System.ServiceProvider.ixx"
    "Phantom.System.SinglePendingTask.ixx"
    "Phantom.System.StableRandom.ixx"
    "Phantom.System.Utility.ixx"
    "empty.cpp"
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
