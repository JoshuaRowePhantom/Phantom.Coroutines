#pragma once

namespace Phantom::Scalable
{

class Server
{
public:
    Server(
        int argc,
        const char** argv
    );

    int Run();
};

}
