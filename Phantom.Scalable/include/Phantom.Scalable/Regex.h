#include <regex>

namespace Phantom::Scalable
{

template<
    typename Char,
    typename Traits
>
auto get_regex_match_results(
    std::basic_regex<Char, Traits> regex,
    std::basic_string_view<Char> string,
    std::regex_constants::match_flag_type flags = std::regex_constants::match_default
)
{
    std::match_results<typename std::basic_string_view<Char>::const_iterator> matchResults;
    std::regex_match(
        string.begin(),
        string.end(),
        matchResults,
        regex,
        flags);
    return matchResults;
}

template<
    typename Iterator
>
auto match_string_view(
    const std::sub_match<Iterator>& submatch
)
{
    return std::basic_string_view(
        submatch.first(),
        submatch.length()
    );
}

}
