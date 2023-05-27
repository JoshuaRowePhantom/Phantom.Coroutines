#include "Phantom.Scalable/Id.h"
#include "Phantom.Scalable/Regex.h"
#include <sstream>
#include <regex>

namespace Phantom::Scalable
{

static std::regex idRegex = std::regex(R"((\w|\d)+(\.((\w|\d)+))*)");
static std::regex idTokenizerRegex = std::regex(R"(\.?(\w|\d)+)");

Id::Id() = default;
Id::~Id() = default;

Id::Id(
    std::string_view value
)
{
    auto match = get_regex_match_results(
        idRegex,
        value
    );

    if (match.empty())
    {
        throw std::invalid_argument("Invalid Id");
    }

    for (auto iterator = std::regex_token_iterator(value.begin(), value.end(), idTokenizerRegex, 1);
        iterator != std::default_sentinel;
        ++iterator)
    {
        elements.push_back(
            *iterator
        );
    }
}

std::ostream& operator<<(
    std::ostream& os,
    const Id& id
    )
{
    std::string_view separator = "";
    for (auto& element : id.elements)
    {
        separator = ".";
        os << separator << element;
    }
    return os;
}

std::istream& operator>>(
    std::istream& is,
    Id& id)
{
    std::string value;
    is >> value;
    id = Id(value);
    return is;
}

std::string Id::str() const
{
    std::ostringstream oss;
    oss << *this;
    return std::move(oss).str();
}

Id::operator bool() const
{
    return !elements.empty();
}

}