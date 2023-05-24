#include "Phantom.Scalable/Server.h"

int main(
    int argc,
    const char** argv
)
{
    Phantom::Scalable::Server server
    {
        argc,
        argv
    };

    return server.Run();
}