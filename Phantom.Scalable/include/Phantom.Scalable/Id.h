#pragma once
#include <ios>
#include <string>
#include <vector>

namespace Phantom::Scalable
{

class Id
{
public:
    Id();
    Id(std::string_view);
    ~Id();

    friend std::istream& operator>>(std::istream& stream, Id&);
    friend std::ostream& operator<<(std::ostream& stream, const Id&);
    std::string str() const;
    explicit operator bool() const;

    std::vector<std::string> elements;
};

}
