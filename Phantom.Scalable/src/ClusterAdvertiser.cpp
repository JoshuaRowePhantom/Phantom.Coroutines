#include "Phantom.Scalable/ClusterAdvertiser.h"
#include "Phantom.Scalable/Scheduling.h"

namespace Phantom::Scalable
{
using namespace std::chrono_literals;

ClusterAdvertiser::ClusterAdvertiser(
    shared_ptr<Network> network,
    Id clusterId,
    std::vector<Address> serverAddresses,
    std::vector<Address> clusterAddresses,
    std::vector<Address> bootstrapAddresses
) :
    m_network{ std::move(network) },
    m_clusterId{ std::move(clusterId) },
    m_serverAddresses{ std::move(serverAddresses) },
    m_clusterAddresses{ std::move(clusterAddresses) },
    m_bootstrapAddresses{ std::move(bootstrapAddresses) },
    m_lastReceivedAdvertisementTime { Scheduler::steady_now() }
{
}

task<> ClusterAdvertiser::OpenSockets(
)
{
    co_return;
}

task<> ClusterAdvertiser::Advertise(
    stop_token stopToken)
{
    async_scope scope;

    for (auto& advertiser : m_advertisers)
    {
        scope.spawn(
            advertiser.Advertise(
                stopToken));
    }

    co_await scope.join();
}

task<> ClusterAdvertiser::MulticastAdvertiser::Advertise(
    stop_token stopToken
)
{
    co_await ExecuteDistributedProbabilityTask(
        stopToken,
        1s,
        10ms,
        [&] { return LookForAdvertisements(); },
        [&] { return AdvertiseOnce(); }
    );
}

task<> ClusterAdvertiser::MulticastAdvertiser::AdvertiseOnce()
{
    Datagram advertisementDatagram =
    {
        .sourceAddress = nullptr,
        .destinationAddress = nullptr,
        .data = {},
    };

    co_await m_socket->Send(
        advertisementDatagram);
}

task<> ClusterAdvertiser::Listen(
    stop_token stopToken
)
{
    async_scope scope;

    for (auto& advertiser : m_advertisers)
    {
        scope.spawn(
            advertiser.Listen(
                stopToken));
    }

    co_await scope.join();
}

task<> ClusterAdvertiser::Listen(
    stop_token stopToken,
    shared_ptr<DatagramSocket> socket
)
{
    co_return;
}

task<> ClusterAdvertiser::Solicit(
    stop_token stopToken
)
{
    while (!stopToken.stop_requested())
    {
        co_await Scheduler::sleep(1s, stopToken);
        {
            auto lock = co_await m_advertisementMutex.scoped_lock_async();
            if (m_lastReceivedAdvertisementTime > Scheduler::steady_now() - 1s)
            {
                continue;
            }
        }
    }
}

task<> ClusterAdvertiser::Run(
    stop_token stopToken
)
{
    co_await OpenSockets();

    stop_callback stopCallback(stopToken, [&]() noexcept
    {
        m_advertisementAvailable.set();
    });

    m_asyncScope.spawn(
        Listen(stopToken));

    co_await m_advertisementAvailable;

    while (!stopToken.stop_requested())
    {

    }

    co_await m_asyncScope.join();
}

}
