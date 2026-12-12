"""Verification Gate 4: Hammersley greedy flow conservation, coverage, and bounds."""
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from hammersley import solve_hammersley_greedy
from lattice import sample_realization
from solvers import solve_dual_01bfs
from verify import verify_covering_flow


def test_small():
    rng = np.random.default_rng(7)
    total = 0
    for n in [2, 3, 5, 10, 15, 30]:
        for q in [0.0, 0.02, 0.1, 0.5, 1.0]:
            for _ in range(50):
                real = sample_realization(n, q, rng)
                h, used_R, used_U = solve_hammersley_greedy(real, return_edges=True)
                verify_covering_flow(real, used_R, used_U, h)
                _, u = solve_dual_01bfs(real)
                assert u <= h <= 2 * n - 2, (n, q, u, h)
                total += 1
    print(f"  Hammersley verifier: {total} realizations, 0 violations")


def test_extremes():
    rng = np.random.default_rng(8)
    for n in [2, 3, 5, 10]:
        real = sample_realization(n, 0.0, rng)
        assert solve_hammersley_greedy(real) == 0
        real = sample_realization(n, 1.0, rng)
        assert solve_hammersley_greedy(real) == 2 * n - 2


def test_benchmark():
    rng = np.random.default_rng(9)
    real = sample_realization(250, 0.002, rng)
    t = time.perf_counter()
    for _ in range(10):
        solve_hammersley_greedy(real)
    elapsed_ms = 1000 * (time.perf_counter() - t) / 10
    print(f"  n=250 Hammersley: {elapsed_ms:.1f} ms/call")
    assert elapsed_ms < 100


if __name__ == "__main__":
    test_extremes()
    test_small()
    test_benchmark()
    print("test_hammersley: PASS")
