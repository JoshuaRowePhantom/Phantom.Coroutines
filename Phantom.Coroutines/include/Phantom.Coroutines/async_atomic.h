#ifndef PHANTOM_COROUTINES_INCLUDE_ASYNC_ATOMIC_H
#define PHANTOM_COROUTINES_INCLUDE_ASYNC_ATOMIC_H
#ifndef PHANTOM_COROUTINES_COMPILING_MODULES
#include <atomic>
#include <concepts>
#include "detail/config_macros.h"
#include "detail/coroutine.h"
#include "detail/immovable_object.h"
#include "double_wide_atomic.h"
#include "policies.h"
#include "type_traits.h"
#endif

static_assert(PHANTOM_COROUTINES_IS_CONFIGURED);
PHANTOM_COROUTINES_ASSERT_IS_MODULE;

namespace Phantom::Coroutines
{

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Continuation = Policies::unspecified
>
struct async_atomic_policy : Policies::policy
{
    Continuation continuation_type;

    constexpr auto operator+(
        Policies::is_specified auto other
        ) const
    {
        return Coroutines::async_atomic_policy
        {
            .continuation_type = continuation_type + other.continuation_type,
        };
    }

    friend constexpr bool operator==(
        const async_atomic_policy& lhs,
        const async_atomic_policy& rhs
        ) = default;
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<typename Policy>
concept is_async_atomic_policy =
is_continuation_type_policy<decltype(Policy::continuation_type)>;

PHANTOM_COROUTINES_MODULE_EXPORT
constexpr is_async_atomic_policy auto default_async_atomic_policy = async_atomic_policy
{
    .continuation_type = default_continuation_type{},
};

PHANTOM_COROUTINES_MODULE_EXPORT
template<
    typename Value,
    auto Policy = Policies::unspecified{}
> class async_atomic
    :
private Policies::policy_consumer,
private detail::immovable_object
{
public:
    static constexpr is_async_atomic_policy auto policy = default_async_atomic_policy + Policy;
    using continuation_type = Policies::policy_type_t<policy.continuation_type>;

private:
    class awaiter;

    struct atomic_value
    {
        Value m_value;
        awaiter* m_awaiters;
    };
    using double_wide_atomic_value = double_wide_value<atomic_value>;
    double_wide_atomic<double_wide_atomic_value> m_doubleWideAtomic;

    void signal_awaiters(
        Value newValue)
    {
    }

    auto signal_awaiters_on_scope_exit(
        Value newValue)
    {
        return scope_exit([&, newValue] { signal_awaiters(newValue); });
    }

    class awaiter
    {
        friend class async_atomic;

        async_atomic* m_atomic;
        std::memory_order m_order;
        Value m_value;
        continuation_type m_continuation;
        awaiter* m_nextAwaiter;

    public:

        awaiter(
            async_atomic* atomic,
            Value value,
            std::memory_order order
        ) :
            m_atomic(atomic),
            m_value(value),
            m_order(order)
        {
        }

        bool await_ready(
        ) const noexcept
        {
            return false;
        }

        bool await_suspend(
            continuation_type continuation
        ) noexcept
        {
            m_continuation = continuation;
            
            double_wide_atomic_value expected = m_atomic->m_doubleWideAtomic.load_inconsistent(
                m_order
            );
            double_wide_atomic_value desired;
            desired->m_value = expected->m_value;

            do
            {
                if (expected->m_value != m_value)
                {
                    // The value has changed, so we don't need to await.
                    m_value = expected->m_value;
                    return false;
                }

                m_nextAwaiter = expected->m_awaiters;
                desired->m_awaiters = this;
            }
            while (!m_atomic->m_doubleWideAtomic.compare_exchange_weak(
                expected,
                desired,
                std::memory_order_acq_rel
            ));

            return true;
        }

        Value await_resume(
        ) const noexcept
        {
            return m_value;
        }
    };

public:
    using value_type = Value;

    explicit async_atomic(
        Value value = Value{}
    ) :
        m_doubleWideAtomic({ value, nullptr })
    {
    }

    auto wait(
        Value value,
        std::memory_order order = std::memory_order_seq_cst
    ) const noexcept
    {
        return awaiter
        {
            const_cast<async_atomic*>(this),
            value,
            order
        };
    }

    auto load(
        std::memory_order order = std::memory_order_seq_cst
    ) const noexcept
    {
        return m_doubleWideAtomic.load_inconsistent(order)->m_value;
    }

    void store(
        Value value,
        std::memory_order order = std::memory_order_seq_cst
    ) noexcept
    {
        exchange(value, order);
    }
    
    auto exchange(
        Value desired,
        std::memory_order = std::memory_order_seq_cst
    ) noexcept
    {
        Value expected = m_doubleWideAtomic.load_inconsistent(std::memory_order_relaxed)->m_value;
        while (!compare_exchange_weak(
            expected,
            desired
        ));
        return expected;
    }

    bool compare_exchange_weak(
        Value& expected,
        Value desired,
        std::memory_order = std::memory_order_seq_cst,
        std::memory_order = std::memory_order_seq_cst
    ) noexcept
    {
        // Do this to load the current m_awaiters value.
        double_wide_atomic_value expectedDoubleWide = m_doubleWideAtomic.load_inconsistent();
        expectedDoubleWide->m_value = expected;

        double_wide_atomic_value desiredDoubleWide;
        desiredDoubleWide->m_value = desired;
        desiredDoubleWide->m_awaiters = expectedDoubleWide->m_awaiters;
        if (expectedDoubleWide->m_value != desired)
        {
            desiredDoubleWide->m_awaiters = nullptr;
        }
        
        if (!m_doubleWideAtomic.compare_exchange_strong(
            expectedDoubleWide,
            desiredDoubleWide
        ))
        {
            expected = expectedDoubleWide->m_value;
            return false;
        }

        if (expected == desired)
        {
            return true;
        }

        awaiter* nextAwaiter;

        for (auto awaiter = expectedDoubleWide->m_awaiters;
            awaiter;
            awaiter = nextAwaiter)
        {
            nextAwaiter = awaiter->m_nextAwaiter;
            awaiter->m_value = desired;
            awaiter->m_continuation.resume();
        }

        return true;
    }

    // Disable warning that we assign in a conditional expression
#pragma warning(suppress: 4706)
    bool compare_exchange_strong(
        Value& expected,
        Value desired,
        std::memory_order = std::memory_order_seq_cst,
        std::memory_order = std::memory_order_seq_cst
    )
    {
        Value weakExpected = expected;
        bool result;
        
        while (
            !(result = compare_exchange_weak(
                weakExpected,
                desired
            ))
            &&
            weakExpected == expected);

        expected = weakExpected;
        return result;
    }
};

} // namespace Phantom::Coroutines
#endif
