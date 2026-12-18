#pragma once

#include <gtest/gtest.h>
import std;
import Phantom.System.Coroutines;

namespace Phantom::Test
{
void ExecuteTest(
    ::Phantom::System::Coroutines::reusable_task<> testTask
);
}

#define ASYNC_TEST_CLASS_NAME(test_suite_name, test_name) test_suite_name ## _ ## test_name ## _AsyncTest

#define ASYNC_TEST_(test_suite_name, test_name, parent_class, parent_id) \
class ASYNC_TEST_CLASS_NAME(test_suite_name, test_name) \
    : public parent_class \
{ \
public: \
    ::Phantom::System::Coroutines::reusable_task<> AsyncTestBody(); \
}; \
\
GTEST_TEST_(test_suite_name, test_name, ASYNC_TEST_CLASS_NAME(test_suite_name, test_name), ::testing::internal::GetTestTypeId()) \
{ \
    ::Phantom::Test::ExecuteTest(AsyncTestBody()); \
} \
\
::Phantom::System::Coroutines::reusable_task<> ASYNC_TEST_CLASS_NAME(test_suite_name, test_name)::AsyncTestBody()

#define ASYNC_TEST(test_suite_name, test_name) ASYNC_TEST_(test_suite_name, test_name, ::testing::Test, ::testing::internal::GetTestTypeId())
#define ASYNC_TEST_F(test_suite_name, test_name) ASYNC_TEST_(test_suite_name, test_name, test_suite_name, ::testing::internal::GetTypeId<test_suite_name>())
