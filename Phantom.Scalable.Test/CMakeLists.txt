# CMakeList.txt : Top-level CMake project file, do global configuration
# and include sub-projects here.
#
cmake_minimum_required (VERSION 3.24)

add_executable(
    Phantom.Scalable.Test
    AnyMessageTests.cpp
    ConsensusTests.cpp
    "EgalitarianPaxosTests.cpp"
    #"PaxosTests.cpp"
    "SchedulingTests.cpp"
    "StandardIncludes.cpp"
    "StandardIncludes.h"
    ${PROTOC_CPP}
    ${PROTOC_H} "AddressTests.cpp" "async_test.cpp" "async_test.h" "IdTests.cpp")

target_compile_definitions(
    Phantom.Scalable.Test
    PUBLIC
    "BOOST_ALL_NO_LIB=1"
)

target_link_libraries(
    Phantom.Scalable.Test
    PUBLIC
    Phantom.System
    Phantom.ProtoStore
    Phantom.Scalable
    GTest::gtest
    GTest::gtest_main
    $<$<CONFIG:RELWITHDEBINFO>:mimalloc>
)

target_include_directories(
    Phantom.Scalable.Test
    PRIVATE
    ${CMAKE_CURRENT_BINARY_DIR}
)

gtest_discover_tests(
    Phantom.Scalable.Test
    EXTRA_ARGS --gtest_break_on_failure=1)
