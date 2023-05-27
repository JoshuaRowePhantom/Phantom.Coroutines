#include "Phantom.Scalable/Scheduling.h"
#include <cmath>
#include <random>

namespace Phantom::Scalable
{

task<> ExecuteDistributedProbabilityTask(
    stop_token stopToken,
    // The amount of time between freshness checks when the task is executing correctly.
    milliseconds freshnessCheckInterval,
    // The amount of time between freshness checks when the task is not executing correctly.
    milliseconds refreshDuration,
    // Get the number of refreshes that have occurred since the last freshness check.
    function<task<size_t>()> freshnessCheck,
    // Perform a refresh
    function<task<>()> refresher
)
{
    // These parameters were checked and found to be pretty dang good for arbitrary tasks.
    const double seedProbabilityOfInaction = 0.999999999;
    bool isRefresher = false;
    std::ranlux48 generator;
    std::uniform_real_distribution<double> distribution;

    while (!stopToken.stop_requested())
    {
    LookForRefreshes:

        // Begin by looking for refreshes.
        // We expect that some other machine in the cluster is already acting
        // to perform refreshes, so we look for them.
        while (!stopToken.stop_requested())
        {
            co_await Scheduler::sleep(2 * freshnessCheckInterval, stopToken);
            if (co_await freshnessCheck() == 0)
            {
                break;
            }
        }

        // We've determined that no other machine is performing refreshes,
        // so now we execute the probabilistic algorithm to become the refresher.
        double inactionCount = 0;
        while (!stopToken.stop_requested())
        {
            ++inactionCount;

            co_await Scheduler::sleep(refreshDuration, stopToken);
            auto refreshCount = co_await freshnessCheck();

            if (refreshCount > 0)
            {
                // We observe another refresher.
                goto LookForRefreshes;
            }

            double inactionProbability = std::pow(
                seedProbabilityOfInaction,
                std::pow(inactionCount, 3.0));

            if (distribution(generator) < inactionProbability)
            {
                // We haven't observed another refresher, but we haven't decided yet it should be us.
                continue;
            }

            // We've decided to become the refresher.
            break;
        }

        inactionCount = 0;

        while (!stopToken.stop_requested())
        {
            co_await refresher();
            co_await Scheduler::sleep(freshnessCheckInterval, stopToken);
            auto refreshCount = co_await freshnessCheck();

            // If there are no other refreshers, we should reset the count of
            // other refreshers so that if something else refreshes we don't
            // stop right away.
            if (refreshCount == 0)
            {
                inactionCount = 0;
                continue;
            }

            // We are the refresher, but someone else is performing refreshes.
            // We should probabilistically stop.
            double inactionProbability = std::pow(
                seedProbabilityOfInaction,
                std::pow(inactionCount, 3.0));

            if (distribution(generator) >= inactionProbability)
            {
                // Someone else is performing refreshes, and we've decided to let them.
                break;
            }
        }
    }
}


}
