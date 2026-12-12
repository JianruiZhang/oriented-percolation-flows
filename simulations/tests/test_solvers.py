"""Verification Gates 2 & 3: exact solvers and monotone DP."""
import itertools
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lattice import sample_realization
from solvers import solve_dual_01bfs, solve_monotone_dp, solve_primal_maxflow


def test_extremes():
    rng = np.random.default_rng(2)
    for n in [2, 3, 5, 10]:
        real = sample_realization(n, 0.0, rng)
        assert solve_primal_maxflow(real) == (2 * n - 2, 0)
        assert solve_dual_01bfs(real) == (2 * n - 2, 0)
        assert solve_monotone_dp(real) == 0
        real = sample_realization(n, 1.0, rng)
        assert solve_primal_maxflow(real) == (0, 2 * n - 2)
        assert solve_dual_01bfs(real) == (0, 2 * n - 2)
        assert solve_monotone_dp(real) == 2 * n - 2


def test_primal_dual_match():
    rng = np.random.default_rng(3)
    total = 0
    for n in [2, 3, 5, 7, 10, 12, 15]:
        for q in [0.05, 0.2, 0.5, 0.8]:
            for _ in range(100):
                real = sample_realization(n, q, rng)
                assert solve_primal_maxflow(real) == solve_dual_01bfs(real)
                total += 1
    print(f"  primal/dual match: {total} realizations, 0 mismatches")


def brute_force_monotone(real):
    """Enumerate all monotone down-right dual paths on n=3,4."""
    n = real.n
    cR = (~real.open_R).astype(int)
    cU = (~real.open_U).astype(int)
    best = -1
    # Path: start (1,n-1), sequence of RIGHT/DOWN steps to (n-1,1),
    # then final DOWN across e_R(n-2,0).
    nr = n - 2  # number of RIGHT steps (from u=1 to u=n-1)
    nd = n - 2  # number of DOWN steps (from v=n-1 to v=1)
    for steps in itertools.product("RD", repeat=nr + nd):
        if steps.count("R") != nr or steps.count("D") != nd:
            continue
        u, v = 1, n - 1
        cost = cU[0][n - 2]  # start entry e_U(0,n-2)
        for s in steps:
            if s == "R":
                cost += cU[u][v - 1]  # crosses e_U(u,v-1)
                u += 1
            else:
                cost += cR[u - 1][v - 1]  # crosses e_R(u-1,v-1)
                v -= 1
        cost += cR[n - 2][0]  # exit e_R(n-2,0)
        best = max(best, cost)
    return best


def test_monotone_bruteforce():
    rng = np.random.default_rng(4)
    for n in [3, 4]:
        for _ in range(50):
            real = sample_realization(n, 0.3, rng)
            assert solve_monotone_dp(real) == brute_force_monotone(real)


def test_monotone_bounds_and_excess():
    rng = np.random.default_rng(5)
    saw_excess_at = set()
    for n in [5, 10, 15]:
        for q in [0.05, 0.2, 0.3, 0.5]:
            for _ in range(100):
                real = sample_realization(n, q, rng)
                _, u = solve_dual_01bfs(real)
                m = solve_monotone_dp(real)
                assert 0 <= m <= u <= 2 * n - 2
                if u - m > 0:
                    saw_excess_at.add(q)
    assert 0.3 in saw_excess_at, "no non-monotone excess observed at q=0.3"


def test_benchmark():
    rng = np.random.default_rng(6)
    real = sample_realization(250, 0.002, rng)
    t = time.perf_counter()
    for _ in range(10):
        solve_dual_01bfs(real)
    elapsed_ms = 1000 * (time.perf_counter() - t) / 10
    print(f"  n=250 dual 0-1 BFS: {elapsed_ms:.1f} ms/call")
    assert elapsed_ms < 150


if __name__ == "__main__":
    test_extremes()
    test_primal_dual_match()
    test_monotone_bruteforce()
    test_monotone_bounds_and_excess()
    test_benchmark()
    print("test_solvers: PASS")
