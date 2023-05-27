#pragma once

#include<ios>
#include<optional>
#include "StandardIncludes.h"

namespace Phantom::Scalable
{

class Address
{
public:
    Address();
    Address(
        std::string_view
    );
    ~Address();

    friend std::istream& operator>>(std::istream& stream, Address&);
    friend std::ostream& operator<<(std::ostream& stream, const Address&);
    explicit operator bool() const;
    std::string str() const;

    std::optional<std::string> host;
    std::optional<uint16_t> prefix;
    std::optional<uint16_t> port;
    std::optional<uint16_t> adapterIndex;

    task<std::vector<Address>> Resolve();
};

}
