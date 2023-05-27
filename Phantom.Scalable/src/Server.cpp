#include "Phantom.Scalable/StandardIncludes.h"
#include "Phantom.Scalable/Server.h"
#include <boost/optional.hpp>
#include <boost/program_options.hpp>

namespace Phantom::Scalable
{

ServerOptions ServerOptions::Parse(
    int argc,
    const char** argv,
    std::ostream& outputStream,
    std::ostream& errorStream
)
{
    namespace po = boost::program_options;

    ServerOptions serverOptions;
    
    po::options_description helpOptions("Help options");
    helpOptions.add_options()
        ("help", po::bool_switch(&serverOptions.help), "Show help message");

    po::options_description communicationOptions("Communications options");
    communicationOptions.add_options()
        ("bootstrapCluster", po::bool_switch(&serverOptions.bootstrapCluster), "Bootstrap the cluster.")
        ("cluster", po::value(&serverOptions.clusterId), "The cluster to join.")
        ("serverAddress", po::value(&serverOptions.serverAddress), "The address the server uses to listen to client requests. The default is [::]:61111/0 and +:61111/0, meaning port 61111 on all interfaces, and the same port using the DNS name of the machine.")
        ("clusterAddress", po::value(&serverOptions.clusterAddress), "The address the server uses to listen to peer requests; defaults to serverAddress.")
        ("bootstrapAddress", po::value(&serverOptions.bootstrapAddress), "The address the server listens to and solicits for cluster joining. Can be a combination of multicast and unicast addresses. Defaults to a multicast address hashed from the cluster id and the serverAddress list.")
        ;

    po::options_description allOptions;
    allOptions
        .add(helpOptions)
        .add(communicationOptions);

    auto parsedOptions = po::parse_command_line(argc, argv, allOptions);
    po::variables_map optionsMap;
    store(parsedOptions, optionsMap);
    notify(optionsMap);

    if (serverOptions.help)
    {
        allOptions.print(outputStream);
    }

    return serverOptions;
}

Server::Server(
    ServerOptions serverOptions
)
{
}

int Server::Run()
{
    return 0;
}

int Server::Run(
    ServerOptions serverOptions
)
{
    Server server{ std::move(serverOptions) };
    return server.Run();
}

int Server::Run(
    int argc,
    const char** argv,
    std::ostream& outputStream,
    std::ostream& errorStream
)
{
    auto serverOptions = ServerOptions::Parse(argc, argv, outputStream, errorStream);

    // If the user asked for help, we're done.
    if (serverOptions.help)
    {
        return 0;
    }

    return Run(std::move(serverOptions));
}

}
