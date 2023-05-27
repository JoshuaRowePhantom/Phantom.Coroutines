#include "Phantom.Scalable/Server.h"
#include <iostream>

int main(
    int argc,
    const char** argv
)
{
    return Phantom::Scalable::Server::Run(
        argc,
        argv,
        std::cout,
        std::cerr);
}
