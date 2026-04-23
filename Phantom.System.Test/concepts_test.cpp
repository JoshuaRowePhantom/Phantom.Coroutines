#include <span>

import Phantom.System.Concepts;

namespace Phantom
{

static_assert(is_span<std::span<int>>);
static_assert(is_span<std::span<int, 1>>);
static_assert(!is_span<int>);

}
