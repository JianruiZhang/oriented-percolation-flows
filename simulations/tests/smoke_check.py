"""Quick smoke check: primal maxflow vs dual 0-1 BFS and monotone DP bounds."""
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lattice import sample_realization
from solvers import solve_primal_maxflow, solve_dual_01bfs, solve_monotone_dp


def main():
    rng = np.random.default_rng(12345)
    mismatch = 0
    total = 0
    bad_bound = 0
    for n in [2, 3, 5, 7, 10, 12, 15]:
        for q in [0.0, 0.05, 0.2, 0.5, 0.8, 1.0]:
            for _ in range(60):
                real = sample_realization(n, q, rng)
                v1, u1 = solve_primal_maxflow(real)
                v2, u2 = solve_dual_01bfs(real)
                m = solve_monotone_dp(real)
                total += 1
                if (v1, u1) != (v2, u2):
                    mismatch += 1
                    if mismatch < 5:
                        print(f"MISMATCH n={n} q={q} primal={(v1,u1)} dual={(v2,u2)}")
                if not (0 <= m <= u1 <= 2 * n - 2):
                    bad_bound += 1
                    if bad_bound < 5:
                        print(f"BAD BOUND n={n} q={q} m={m} u={u1}")
    print(f"total={total} mismatch={mismatch} bad_bound={bad_bound}")

    real = sample_realization(250, 0.002, rng)
    t = time.perf_counter()
    v, u = solve_dual_01bfs(real)
    print(f"n=250 dual: V={v} U={u} time={1000*(time.perf_counter()-t):.1f}ms")


if __name__ == "__main__":
    main()
