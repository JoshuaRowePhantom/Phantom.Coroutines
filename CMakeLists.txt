cmake_minimum_required (VERSION 3.24)

find_package(cmakerc REQUIRED)
find_package(gtest REQUIRED)
enable_testing()

set(CMAKE_COMPILE_WARNING_AS_ERROR ON)
set(CMAKE_CXX_STANDARD 23)

if (MSVC)
	add_compile_definitions(_SILENCE_ALL_CXX20_DEPRECATION_WARNINGS)
	add_compile_definitions(_SILENCE_ALL_CXX17_DEPRECATION_WARNINGS)
endif()

add_subdirectory ("Phantom.System")
add_subdirectory ("Phantom.System.Test") 
