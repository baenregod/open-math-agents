"""Reproduce the single-repeated-odd-prime screens with exact integer arithmetic."""

from collections import Counter
from functools import cache
from math import prod


@cache
def factors(n):
    """Prime factors with multiplicity, by trial division."""
    assert n > 0
    result = []
    q = 2
    while q * q <= n:
        while n % q == 0:
            result.append(q)
            n //= q
        q = 3 if q == 2 else q + 2
    if n != 1:
        result.append(n)
    return tuple(result)


def shift_factors(p, d):
    # This identity keeps the largest trial divisions in the d=6 screen small.
    if d % 3 == 0:
        x = p ** (d // 3)
        return factors(x + 1) + factors(x * x - x + 1)
    return factors(p**d + 1)


def forest(roots, core_prime):
    """Count every visit to an odd noncore prime, including internal vertices."""
    visits = Counter()
    leaves = Counter()
    stack = list(roots)
    while stack:
        q = stack.pop()
        if q in (2, core_prime):
            leaves[q] += 1
        else:
            visits[q] += 1
            stack.extend(factors(q + 1))
    return visits, leaves


@cache
def screen(p, d):
    visits, leaves = forest(shift_factors(p, d), p)
    # At 3 and 7, at most one occurrence is available outside the core.
    # If p is 1 mod 3, the binary seed already uses the unique occurrence of 3.
    passes = visits[3] <= 1 and visits[7] <= 1 and (p % 3 != 1 or visits[3] == 0)
    return passes, prod(q**e for q, e in leaves.items())


def reconstruct(a, p, e):
    """Check a fixed binary exponent and core, and recover its forced simple primes."""
    roots = factors(2**a + 1) + shift_factors(p, e)
    visits, leaves = forest(roots, p)
    if any(count != 1 for count in visits.values()):
        return None
    if leaves != Counter({2: a + 1, p: e}):
        return None
    n = 2**a * p**e * prod(visits)
    sigma = (2**a + 1) * (p**e + 1) * prod(q + 1 for q in visits)
    assert sigma == 2 * n
    return n


def main():
    # These two known unitary perfect numbers each have one repeated odd prime.
    assert reconstruct(1, 3, 2) == 90
    assert reconstruct(18, 5, 4) == 146361946186458562560000

    primes = [p for p in range(3, 2100, 2) if factors(p) == (p,)]
    assert len(primes) == 316
    allowed = {d: [p for p in primes if screen(p, d)[0]] for d in (1, 2, 3, 4)}
    squares = [p for p in allowed[2] if screen(p, 2)[1] < 2 * p**2]
    assert squares == [3, 5, 11, 181]
    assert len(allowed[1]) == 33
    assert allowed[2] == [3, 5, 11, 179, 181, 1439]
    assert allowed[3] == [3]
    assert allowed[4] == [3, 5, 11]
    print("Square cores", squares)
    for d in (1, 2, 3, 4):
        print(f"Odd multiples of {d}: {len(allowed[d])} candidates", allowed[d])
    for d, D in ((2, 6), (4, 12)):
        paired = [p for p in allowed[d] if p >= 5 and screen(p, D)[0]]
        assert paired == []
        print(f"Odd multiples of {D}, 5 <= p < 2100:", paired)


if __name__ == "__main__":
    main()
