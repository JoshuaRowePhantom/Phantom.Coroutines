#include "StandardIncludes.h"
#include "Phantom.Scalable/Address.h"

namespace Phantom::Scalable
{

TEST(AddressTests, Default_construction_is_empty)
{
    Address address;
    EXPECT_FALSE(address);
    EXPECT_FALSE(address.host.has_value());
    EXPECT_FALSE(address.port.has_value());
    EXPECT_FALSE(address.prefix.has_value());
    EXPECT_FALSE(address.adapterIndex.has_value());
    EXPECT_TRUE(!address);
}

TEST(AddressTests, Parse_host)
{
    Address address("abc");
    EXPECT_TRUE(address);
    EXPECT_EQ(address.host, "abc");
    EXPECT_FALSE(address.port.has_value());
    EXPECT_FALSE(address.prefix.has_value());
    EXPECT_FALSE(address.adapterIndex.has_value());
}

TEST(AddressTests, Parse_parts)
{
    Address address("abc:80/120%5");
    EXPECT_TRUE(address);
    EXPECT_EQ(address.host, "abc");
    EXPECT_EQ(address.port, 80);
    EXPECT_EQ(address.prefix, 120);
    EXPECT_EQ(address.adapterIndex, 5);
}

}