module;

#include <assert.h>

export module Phantom.System.LifetimeTracker;

import std;

export namespace Phantom
{

class lifetime_tracker;

class lifetime_statistics
{
public:
    std::size_t construction_count = 0;
    std::size_t copy_construction_count = 0;
    std::size_t move_construction_count = 0;
    std::size_t destruction_count = 0;
    std::size_t replace_count = 0;
    std::size_t copy_count = 0;
    std::size_t move_into_count = 0;
    std::size_t move_from_count = 0;
    std::size_t instance_count = 0;
    bool used_after_move = false;

    inline lifetime_tracker tracker();
};

class lifetime_tracker
{
    friend class lifetime_statistics;
    
    lifetime_statistics * m_statistics;
    bool m_movedFrom = false;

    lifetime_tracker(
        lifetime_statistics* statistics
    ) : m_statistics(
        statistics)
    {
        m_statistics->construction_count++;
        m_statistics->instance_count++;
    }

public:
    lifetime_tracker(
        const lifetime_tracker& other
    ) : m_statistics(
        other.m_statistics)
    {
        m_statistics->construction_count++;
        m_statistics->instance_count++;
        m_statistics->copy_construction_count++;
    }

    lifetime_tracker(
        lifetime_tracker&& other
    ) : m_statistics(
        other.m_statistics)
    {
        m_statistics->construction_count++;
        m_statistics->instance_count++;
        m_statistics->move_construction_count++;
        other.m_movedFrom = true;
    }

    ~lifetime_tracker()
    {
        m_statistics->destruction_count++;
        m_statistics->instance_count--;
    }

    lifetime_tracker& operator=(
        const lifetime_tracker& other)
    {
        m_statistics->instance_count--;
        m_statistics->replace_count++;
        m_statistics = other.m_statistics;
        m_movedFrom = other.m_movedFrom;
        m_statistics->copy_count++;
        m_statistics->instance_count++;
        return *this;
    }

    lifetime_tracker& operator=(
        lifetime_tracker&& other
        ) noexcept
    {
        m_statistics->instance_count--;
        m_statistics->replace_count++;
        m_statistics->move_into_count++;
        m_statistics = other.m_statistics;
        m_movedFrom = other.m_movedFrom;
        m_statistics->move_from_count++;
        m_statistics->instance_count++;
        return *this;
    }

    bool use() const
    {
        assert(m_statistics);
        assert(!m_movedFrom);
        if (m_movedFrom)
        {
            m_statistics->used_after_move = true;
        }

        return !m_movedFrom;
    }

    bool moved_from() const
    {
        return m_movedFrom;
    }

    bool operator==(
        const lifetime_statistics& other
        ) const
    {
        return m_statistics == &other;
    }
};

lifetime_tracker lifetime_statistics::tracker()
{
    return lifetime_tracker(this);
}

}
