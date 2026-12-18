cmake_minimum_required (VERSION 4.5)

add_library (
    Phantom.System
    STATIC
)

target_sources(
    Phantom.System
    PUBLIC
    FILE_SET CXX_MODULES
    TYPE CXX_MODULES
    FILES
    "Coroutines.ixx"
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
)

target_link_libraries(
    Phantom.System
    Phantom.Coroutines.Modules
)

# MSVC treats .ixx as an interface even for module implementation units.
set(single_pending_task_impl "Phantom.System.SinglePendingTask.Impl.ixx")
if(MSVC)
    configure_file(
        "${single_pending_task_impl}"
        "${CMAKE_CURRENT_BINARY_DIR}/Phantom.System.SinglePendingTask.Impl.cpp"
        COPYONLY
    )
    set(single_pending_task_impl "${CMAKE_CURRENT_BINARY_DIR}/Phantom.System.SinglePendingTask.Impl.cpp")
endif()
target_sources(Phantom.System PRIVATE "${single_pending_task_impl}")

target_include_directories(
    Phantom.System
    PUBLIC
    ..
)
