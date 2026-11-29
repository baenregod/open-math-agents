"""Reproducible partial result for the fixed-core step of Erdos problem 1052.

Assume the balance in Left to Solve PR #45278, H2: b=2^a*c, c odd
and powerful, S a set of distinct primes coprime to b, and
u * product(q+1 for q in S) = 2*b * product(S), with u=sigma*(b).
Write Omega(c) for the number of prime factors counted with multiplicity.

If a/t is an odd integer, 2^t+1 divides 2^a+1, which divides u.
Start with any supplied odd prime factors of 2^t+1, including repetitions
only when their product divides it. The demand at each prime q is a
certified lower bound on its exponent on the left. If q divides c,
charge max(2,demand) to Omega(c). Otherwise positive demand forces q in S,
with demand at most one; now add the odd factors of q+1 to the demand.
All these descendants are smaller than q. Process largest first. Each
actual completion follows one permitted path; distinct core primes are
charged once. The minimum path cost is therefore a rigorous lower bound.

These checks omit sigma*(c), unlisted seed factors, and unforced primes.
The minimum refers to the relaxed search, not existence of a completion.
Run with Python 3.9+; standard library only. No input or network required.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod


@lru_cache(maxsize=None)
def odd_factors(number):
    """List all odd prime factors, repeated with multiplicity."""
    while number % 2 == 0:
        number //= 2
    factors = []
    trial = 3
    while trial * trial <= number:
        while number % trial == 0:
            factors.append(trial)
            number //= trial
        trial += 2
    if number > 1:
        factors.append(number)
    return tuple(factors)


def minimum_cost(roots):
    @lru_cache(maxsize=None)
    def visit(state):
        if not state:
            return 0
        q, demand = state[-1]
        remaining = state[:-1]
        core_cost = max(2, demand) + visit(remaining)
        if demand > 1:
            return core_cost
        simple = Counter(dict(remaining))
        simple.update(odd_factors(q + 1))
        return min(core_cost, visit(tuple(sorted(simple.items()))))

    return visit(tuple(sorted(Counter(roots).items())))


def check_no_smaller_support(roots, bound):
    """Independently enumerate every possible core support below bound."""
    closure = set(roots)
    pending = list(closure)
    while pending:
        for child in odd_factors(pending.pop() + 1):
            if child not in closure:
                closure.add(child)
                pending.append(child)
    order = sorted(closure, reverse=True)
    for size in range((bound - 1) // 2 + 1):
        for subset in combinations(order, size):
            core = set(subset)
            counts = Counter(roots)
            spent = 0
            for q in order:
                if q in core:
                    spent += max(2, counts[q])
                elif counts[q] > 1:
                    break
                elif counts[q] == 1:
                    counts.update(odd_factors(q + 1))
            else:
                if spent < bound:
                    raise ValueError((roots, subset, spent, bound))


# Each line applies to all a = t * (positive odd integer).
CASES = (
    (641, (3, 1283, 32051, 139739, 353833, 1078163), 10),
    (614, (5, 1229, 7369, 93329, 254197, 1021697), 10),
    (1858, (5, 7433, 11149, 85469, 319577, 858397), 10),
    (2654, (5, 5309, 100853, 180473, 541417, 2011733), 10),
    (236, (17, 1889, 11329, 84961), 8),
    (232, (257, 929, 5569, 8353), 8),
    (6176, (641, 6700417, 49409, 592897, 790529), 10),
)


if __name__ == "__main__":
    for t, roots, claimed in CASES:
        if any(odd_factors(q) != (q,) for q in roots):
            raise ValueError("Nonprime seed")
        modulus = prod(roots)
        if pow(2, t, modulus) != modulus - 1:
            raise ValueError("Seed product does not divide 2^t+1")
        value = minimum_cost(roots)
        if value != claimed:
            raise ValueError((t, claimed, value))
        check_no_smaller_support(roots, claimed)
        print(f"a = {t} times an odd integer: Omega(c) >= {value}")
