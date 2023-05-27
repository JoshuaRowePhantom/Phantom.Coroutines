#include "StandardIncludes.h"
#include "Phantom.Scalable/Id.h"

namespace Phantom::Scalable
{

TEST(IdTests, Default_constructor_is_empty)
{
    Id id;
    ASSERT_FALSE(id);
    ASSERT_EQ(id.elements.size(), 0);
}

TEST(IdTests, Parse_parses_one_element)
{
    using namespace std::literals;
    Id id = "abc"sv;
    ASSERT_TRUE(id);
    std::vector<std::string> expectedElements
    {
        "abc"
    };

    ASSERT_EQ(id.elements, expectedElements);
}

TEST(IdTests, Parse_parses_multiple_elements)
{
    using namespace std::literals;
    Id id = "abc.def"sv;
    ASSERT_TRUE(id);
    std::vector<std::string> expectedElements
    {
        "abc",
        "def"
    };

    ASSERT_EQ(id.elements, expectedElements);
}

TEST(IdTests, Parse_fails_on_invalid_id)
{
    using namespace std::literals;
    ASSERT_THROW(Id("abc..def"sv), std::invalid_argument);
}

}