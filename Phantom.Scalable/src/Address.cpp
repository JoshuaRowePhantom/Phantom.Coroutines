#include "Phantom.Scalable/Address.h"
#include "Phantom.Scalable/Regex.h"
#include <boost/lexical_cast.hpp>
#include <regex>
#include <sstream>

namespace Phantom::Scalable
{

static std::regex addressRegex(R"(([^:/%]*)(:(\d+))?(/(\d+))?(%(\d+))?)");

Address::Address() = default;
Address::~Address() = default;

Address::Address(
    std::string_view value
)
{
    auto match = get_regex_match_results(
        addressRegex,
        value
    );
    
    if (match.empty())
    {
        throw std::invalid_argument("Invalid address");
    }

    host = match[1].str();

    if (match[3].matched)
    {
        port = boost::lexical_cast<uint16_t>(match[3].str());
    }

    if (match[5].matched)
    {
        prefix = boost::lexical_cast<uint16_t>(match[5].str());
    }

    if (match[7].matched)
    {
        adapterIndex = boost::lexical_cast<uint16_t>(match[7].str());
    }
}

Address::operator bool() const
{
    return host.operator bool();
}

std::istream& operator>>(
    std::istream& stream,
    Address& address
    )
{
    std::string value;
    stream >> value;
    address = Address(value);
    return stream;
}

std::ostream& operator<<(
    std::ostream& stream,
    const Address& address
    )
{
    if (!address.host
        || address.host->empty())
    {
        stream << "+";
    }
    else
    {
        stream << *address.host;
    }

    if (address.port)
    {
        stream << ":" << *address.port;
    }
    if (address.prefix)
    {
        stream << "/" << *address.prefix;
    }
    if (address.adapterIndex)
    {
        stream << "%" << *address.adapterIndex;
    }
    
    return stream;
}

std::string Address::str() const
{
    std::ostringstream woss;
    woss << *this;
    return std::move(woss).str();
}
}