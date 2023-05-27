#pragma once
#include <ios>
#include <filesystem>
#include <optional>
#include <string>
#include <vector>
#include "Address.h"
#include "Id.h"

namespace Phantom::Scalable
{

struct ServerOptions
{
    static ServerOptions Parse(
        int argc,
        const char** argv,
        std::ostream& outputStream,
        std::ostream& errorStream
    );

    bool help = false;
    bool bootstrapCluster = false;
    std::vector<Address> serverAddress;
    std::vector<Address> clusterAddress;
    std::vector<Address> bootstrapAddress;
    Id nodeId;
    Id clusterId;
    std::filesystem::path dataRoot;
};

class Server
{
    ServerOptions serverOptions;

public:
    Server(
        ServerOptions serverOptions
    );

    int Run();

    static int Run(
        ServerOptions
    );

    static int Run(
        int argc,
        const char** argv,
        std::ostream& outputStream,
        std::ostream& errorStream
    );
};

}
