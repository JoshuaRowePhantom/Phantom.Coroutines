#include "StandardIncludes.h"
#include "Address.h"
#include "Id.h"
#include "Network.h"
#include <list>
#include <vector>

namespace Phantom::Scalable
{

struct ClusterAdvertisement
{
};

class ClusterAdvertiser
{
    const std::shared_ptr<Network> m_network;
    const Id m_clusterId;

    async_scope m_asyncScope;

    async_manual_reset_event m_advertisementAvailable;
    async_mutex m_advertisementMutex;
    std::optional<ClusterAdvertisement> m_authoritativeAdvertisement;
    std::vector<ClusterAdvertisement> m_unauthoritativeAdvertisements;
    std::vector<Address> m_receivedClusterAddresses;
    steady_time_point m_lastReceivedAdvertisementTime;

    struct MulticastAdvertiser
    {
        std::shared_ptr<DatagramSocket> m_socket;
        std::atomic<size_t> m_multicastAdvertisementsReceived;

        task<> Advertise(
            stop_token
        );

        task<> Listen(
            stop_token
        );

        task<> AdvertiseOnce();

        task<size_t> LookForAdvertisements();
    };

    std::list<MulticastAdvertiser> m_advertisers;

    std::vector<Address> m_serverAddresses;
    std::vector<Address> m_clusterAddresses;
    std::vector<Address> m_bootstrapAddresses;
    std::vector<shared_ptr<DatagramSocket>> m_unicastSockets;
    std::vector<std::atomic<size_t>> m_multicastAdvertisementsReceived;

    task<> OpenSockets();
    task<> Listen(stop_token);
    
    task<> Listen(
        stop_token, 
        shared_ptr<DatagramSocket> socket
    );

    task<> Solicit(stop_token);
    task<> Advertise(stop_token);

public:
    ClusterAdvertiser(
        std::shared_ptr<Network> network,
        Id clusterId,
        std::vector<Address> serverAddresses,
        std::vector<Address> clusterAddresses,
        std::vector<Address> bootstrapAddresses
    );

    task<> Run(
        stop_token
    );

    void SetAuthoritativeClusterAdvertisement(
        ClusterAdvertisement advertisement
    );

    async_generator<Address> ReceiveClusterAddresses(
        stop_token);
};

}
