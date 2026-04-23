
add_executable(
    Phantom.System.Test
    "ArgumentConverterTests.cpp"
    "as_awaitable_tests.cpp"
    "async_bound_tests.cpp"
    "async_reader_writer_lock_tests.cpp"
    "async_ring_buffer_tests.cpp"
    "async_test.cpp"
    "async_test.h" 
    "async_utility_concept_tests.cpp"
    "async_value_source_tests.cpp"
    "batching_worker_tests.cpp"
    "concepts_test.cpp" 
    "crc32_test.cpp"
    "encompassing_pending_task_tests.cpp"
    "hash_tests.cpp"
    "invoke_as_awaitable_tests.cpp"
    "merge_tests.cpp"
    "move_and_copy_counter.ixx"
    "pooled_ptr_tests.cpp" 
    "scope_tests.cpp" 
    "service_provider_tests.cpp" 
    "single_pending_task_tests.cpp" 
    "StandardIncludes.h"
    "ThreadingTests.cpp"
    "utility_test.cpp"
)

target_link_libraries(
    Phantom.System.Test
    Phantom.System
    GTest::gtest
    GTest::gtest_main
    Phantom.Coroutines.Modules
)

target_sources(
    Phantom.System.Test
    PRIVATE
    FILE_SET CXX_MODULES
    TYPE CXX_MODULES
    FILES
    "move_and_copy_counter.ixx"
)

enable_testing()

gtest_discover_tests(Phantom.System.Test)
