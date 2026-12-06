"""Ducci collapse depth D(z) of the wheel word W_{P(z)} (Table in Section 6 of the Gilbreath paper).

W_{P(z)} is the cyclic word of normalized gaps (u_{j+1} - u_j)/2 - 1 between consecutive units
u_0 = 1 < u_1 < ... < u_{phi-1} = P(z) - 1 modulo the primorial P(z), with u_phi = P(z) + 1.
D(z) is the first depth i at which the cyclic Ducci iterate (|a_j - a_{j+1}|, indices mod phi)
takes only the values 0 and 1. The script also prints phi(P(z)), the largest letter of W_{P(z)}
and the row-0 sum, which equals P(z)/2 - phi(P(z)).

Usage:  python ducci_D.py 3 5 7 11 13 17 19 23
(z = 23 needs about 1 GB of memory and a few seconds; z = 29 would need about 30 GB.)
"""
import sys

import numpy as np


def primes_up_to(z):
    return [p for p in range(2, z + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def wheel_word(z):
    ps = primes_up_to(z)
    M = 1
    for p in ps:
        M *= p
    unit = np.ones(M + 2, dtype=bool)
    unit[0] = False
    for p in ps:
        unit[::p] = False
    u = np.flatnonzero(unit[:M]).astype(np.int64)
    del unit
    gaps = np.diff(np.append(u, M + 1))
    return M, (gaps // 2 - 1).astype(np.int32)


def collapse_depth(W, max_depth=10_000):
    E = W.copy()
    for i in range(max_depth + 1):
        if E.max() <= 1:
            return i
        E = np.abs(E - np.roll(E, -1))
    return None


def main():
    zs = [int(a) for a in sys.argv[1:]] or [3, 5, 7, 11, 13, 17, 19]
    print("z  P(z)  phi(P(z))  max W  sum W  (P/2 - phi)  D(z)")
    for z in zs:
        M, W = wheel_word(z)
        print(z, M, len(W), int(W.max()), int(W.astype(np.int64).sum()), M // 2 - len(W), collapse_depth(W))


if __name__ == "__main__":
    main()
