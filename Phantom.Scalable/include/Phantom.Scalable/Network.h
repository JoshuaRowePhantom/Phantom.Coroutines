#include "Address.h"
#include "StandardIncludes.h"
#include <span>

namespace Phantom::Scalable
{

class NetworkAddress
{
public:
    NetworkAddress() = delete;

    bool IsUnicast() const { return !IsMulticast(); }
    bool IsMulticast() const { return false; }
};

struct Datagram
{
    const NetworkAddress* sourceAddress;
    const NetworkAddress* destinationAddress;
    buffer data;
};

class DatagramSocket
{
public:
    virtual const NetworkAddress& SourceAddress(
    ) const = 0;
    
    virtual const NetworkAddress& DestinationAddress(
    ) const = 0;

    virtual task<> Send(
        Datagram
    ) = 0;

    virtual async_generator<Datagram> Receive(
    ) = 0;
};

class Network
{
public:
    virtual task<shared_ptr<DatagramSocket>> CreateDatagramSocket(
        Address sourceAddress,
        Address destinationAddress
    ) = 0;

    virtual task<std::vector<NetworkAddress>> GetSourceAddresses() = 0;
    virtual task<std::vector<Address>> GetNodeAddresses() = 0;
};

}
