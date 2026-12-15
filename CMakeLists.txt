cmake_minimum_required (VERSION 4.5)
set(CMAKE_CXX_STANDARD 23)
project(Phantom.Coroutines)

find_package(GTest REQUIRED)

option(DISABLE_COMPILE_MODULES "Disable compiling modules and module tests" OFF)
option(DISABLE_LINK_MODULES "Disable linking module tests" OFF)

set(CMAKE_COMPILE_WARNING_AS_ERROR ON)
add_compile_options($<$<CXX_COMPILER_ID:MSVC>:/W4>)

if (CMAKE_CXX_COMPILER_ID STREQUAL "MSVC")
    if(CMAKE_SIZEOF_VOID_P EQUAL 8)
        # This is to make Intellisense work.
        add_compile_definitions(_M_AMD64=100)
    endif()

    string(REPLACE "/Ob1" "/Ob3" CMAKE_CXX_FLAGS_RELWITHDEBINFO ${CMAKE_CXX_FLAGS_RELWITHDEBINFO})

    add_compile_options($<$<CONFIG:Debug>:/fsanitize=address>)

    add_compile_options($<$<CONFIG:RelWithDebInfo>:/GL>)
    add_link_options($<$<CONFIG:RelWithDebInfo>:/LTCG>)
    string(REPLACE "/INCREMENTAL" "" CMAKE_EXE_LINKER_FLAGS_RELWITHDEBINFO ${CMAKE_EXE_LINKER_FLAGS_RELWITHDEBINFO})
endif()

if (CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    if(WIN32 AND CMAKE_CXX_SIMULATE_ID STREQUAL "MSVC")
        # Synthetic std BMIs inherit these options from their consumers.
        # We need this because std.ixx otherwise produces a warning:
        # modules\std.ixx(43,10): error G8996DDAE: '#include <filename>' attaches the declarations to the named module 'std', which is not usually intended; consider moving that directive before the module declaration [-Werror,-Winclude-angled-in-module-purview]
        add_compile_options(-Wno-include-angled-in-module-purview)
    endif()
    if(LINUX)
        add_compile_options(-stdlib=libc++)
        add_link_options(-stdlib=libc++ -latomic)
    endif()
    set(ENABLE_LINK_MODULES OFF)
endif()

enable_testing()

add_subdirectory(Phantom.Coroutines)
add_subdirectory(Phantom.Coroutines.Modules)
add_subdirectory(Phantom.Coroutines.Test)
add_subdirectory(Phantom.Coroutines.cppcoro)
add_subdirectory(Phantom.Coroutines.cppcoro.Test)
