#pragma once

#include <gtest/gtest.h>
import std;
import Phantom.System.Utility;

#ifdef NDEBUG
#define PerformanceTest(name) name
#else
#define PerformanceTest(name) DISABLED_ ## name
#endif
