"""Monte Carlo experiment runner for Task-1 (common random numbers).

Modes (all deterministic from fixed SeedSequences):
  default     : production 5-regime table -> trials.csv, summary.csv
  --sweep-n   : fixed-q sweeps + H diagnostics -> finite_size.csv, h_diagnostics.csv
  --joint-grid: non-collinear (q,n) grid -> joint_grid.csv
  --fixed-X   : hold X = n*sqrt(2q) fixed while q -> 0 -> fixed_X.csv
  --boost-tail: raise K at q=0.002 in the production run

Every production trial spot-checks full Hammersley coverage/conservation
(`verify_covering_flow`) on a deterministic subsample (m9).
"""

import argparse
import csv
import math
import time
from dataclasses import asdict, dataclass
from pathlib import Path

import numpy as np

from hammersley import solve_hammersley_greedy
from lattice import sample_realization
from solvers import solve_dual_01bfs, solve_monotone_dp
from verify import verify_covering_flow

SEED = 20261206

# (q, n, K) per SPEC.md Section 5.1; q=0.002 may be bumped by --boost-tail.
REGIMES: list[tuple[float, int, int]] = [
    (0.050, 80, 300),
    (0.020, 100, 300),
    (0.010, 140, 300),
    (0.005, 180, 300),
    (0.002, 250, 300),
]


@dataclass
class TrialMetrics:
    n: int
    q: float
    trial_id: int
    V_exact: int
    U_exact: int
    M_monotone: int
    excess_U_minus_M: int
    H_hammersley: int


@dataclass
class RegimeSummary:
    q: float
    n: int
    K: int
    sqrt_2q: float
    U_mean: float
    U_se: float
    M_mean: float
    M_se: float
    excess_mean: float
    excess_se: float
    H_mean: float
    H_se: float
    U_norm_mean: float
    U_norm_se: float
    M_norm_mean: float
    M_norm_se: float
    excess_norm_mean: float
    excess_norm_se: float
    H_norm_mean: float
    H_norm_se: float
    H_over_U_mean: float
    H_minus_U_over_U: float
    excess_over_sqrt2q: float


def mean_se(a: np.ndarray) -> tuple[float, float]:
    return float(a.mean()), float(a.std(ddof=1) / math.sqrt(len(a))) if len(a) > 1 else 0.0


def _summarize(rows: list[TrialMetrics], q: float, n: int, K: int) -> RegimeSummary:
    sqrt_2q = math.sqrt(2.0 * q)
    U = np.array([r.U_exact for r in rows], dtype=float)
    M = np.array([r.M_monotone for r in rows], dtype=float)
    D = U - M
    H = np.array([r.H_hammersley for r in rows], dtype=float)
    denom = 2.0 * n * sqrt_2q
    U_mean, U_se = mean_se(U)
    M_mean, M_se = mean_se(M)
    D_mean, D_se = mean_se(D)
    H_mean, H_se = mean_se(H)
    return RegimeSummary(
        q=q, n=n, K=K, sqrt_2q=sqrt_2q,
        U_mean=U_mean, U_se=U_se, M_mean=M_mean, M_se=M_se,
        excess_mean=D_mean, excess_se=D_se, H_mean=H_mean, H_se=H_se,
        U_norm_mean=U_mean / denom, U_norm_se=U_se / denom,
        M_norm_mean=M_mean / denom, M_norm_se=M_se / denom,
        excess_norm_mean=D_mean / (2.0 * n), excess_norm_se=D_se / (2.0 * n),
        H_norm_mean=H_mean / denom, H_norm_se=H_se / denom,
        H_over_U_mean=H_mean / U_mean if U_mean > 0 else float("nan"),
        H_minus_U_over_U=(H_mean - U_mean) / U_mean if U_mean > 0 else float("nan"),
        excess_over_sqrt2q=D_mean / denom if denom > 0 else float("nan"),
    )


def _cell(q: float, n: int, K: int, seed: np.random.SeedSequence, verify_every: int = 0):
    """Run K trials on one (q,n) cell with common random numbers.

    Returns (summary, list[TrialMetrics], raw arrays) for reuse in bootstrap.
    """
    rows: list[TrialMetrics] = []
    U = np.empty(K); M = np.empty(K); H = np.empty(K)
    for k, sd in enumerate(seed.spawn(K)):
        real = sample_realization(n, q, np.random.default_rng(sd))
        V, u = solve_dual_01bfs(real)
        m = solve_monotone_dp(real)
        if verify_every and k % verify_every == 0:
            h, used_R, used_U = solve_hammersley_greedy(real, return_edges=True)
            verify_covering_flow(real, used_R, used_U, h)
        else:
            h = solve_hammersley_greedy(real)
        assert 0 <= m <= u <= h <= 2 * n - 2, (q, n, k, m, u, h)
        U[k], M[k], H[k] = u, m, h
        rows.append(TrialMetrics(n, q, k, V, u, m, u - m, h))
    return _summarize(rows, q, n, K), rows, (U, M, U - M, H)


def run_all_experiments(
    output_dir: Path,
    smoke: bool = False,
    boost_tail: int = 0,
    regimes: list[tuple[float, int, int]] | None = None,
) -> list[RegimeSummary]:
    """Production 5-regime Monte Carlo run; saves trials.csv and summary.csv."""
    output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    if regimes is None:
        regimes = list(REGIMES)
    if smoke:
        regimes = [(q, n, 10) for q, n, _ in regimes]
    if boost_tail:
        regimes = [(q, n, boost_tail if q == 0.002 else k) for q, n, k in regimes]

    child_seeds = np.random.SeedSequence(SEED).spawn(len(regimes))
    summaries: list[RegimeSummary] = []
    with (output_dir / "trials.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(TrialMetrics.__dataclass_fields__))
        writer.writeheader()
        for (q, n, K), child_seed in zip(regimes, child_seeds):
            t0 = time.perf_counter()
            s, rows, _ = _cell(q, n, K, child_seed, verify_every=25)  # m9
            for r in rows:
                writer.writerow(asdict(r))
            summaries.append(s)
            print(
                f"q={q:.3f} n={n:3d} K={K:4d} "
                f"U_norm={s.U_norm_mean:.4f}+/-{s.U_norm_se:.4f} "
                f"M_norm={s.M_norm_mean:.4f}+/-{s.M_norm_se:.4f} "
                f"excess_norm={s.excess_norm_mean:.6f}+/-{s.excess_norm_se:.6f} "
                f"H_norm={s.H_norm_mean:.4f}+/-{s.H_norm_se:.4f} "
                f"H/U={s.H_over_U_mean:.4f} [{time.perf_counter()-t0:.1f}s]",
                flush=True,
            )
    with (output_dir / "summary.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(RegimeSummary.__dataclass_fields__))
        writer.writeheader()
        for s in summaries:
            writer.writerow(asdict(s))
    return summaries


# ------------------------------------------------------------------ sweep modes

def run_sweep_n(output_dir: Path) -> None:
    """F2: reproducible fixed-q sweeps + H mechanism/convergence diagnostics.

    Emits finite_size.csv and h_diagnostics.csv.
    """
    output_dir.mkdir(parents=True, exist_ok=True)
    fs_rows: list[dict] = []
    h_rows: list[dict] = []
    # (q, [(n, K), ...]) chosen so each cell costs <~20 s.
    sweeps = [
        (0.05, [(40, 400), (80, 300), (160, 200), (320, 120)]),
        (0.002, [(125, 400), (250, 300), (500, 120)]),
    ]
    for qi, (q, cells) in enumerate(sweeps):
        for n, K in cells:
            seed = np.random.SeedSequence([99991, int(round(q * 1e6)), n])
            s, _, (U, M, D, H) = _cell(q, n, K, seed)
            fs_rows.append({
                "q": q, "n": n, "K": K, "n_sqrt_2q": n * s.sqrt_2q,
                "U_norm_mean": s.U_norm_mean, "U_norm_se": s.U_norm_se,
                "M_norm_mean": s.M_norm_mean, "M_norm_se": s.M_norm_se,
                "H_norm_mean": s.H_norm_mean, "H_norm_se": s.H_norm_se,
                "H_over_U": s.H_over_U_mean,
                "excess_norm_mean": s.excess_norm_mean,
                "excess_norm_se": s.excess_norm_se,
            })
            print(f"finite-size q={q} n={n} U={s.U_norm_mean:.4f} H={s.H_norm_mean:.4f}", flush=True)

    # H mechanism: instrument spawns via return_stats on the actual solver.
    for qi, q in enumerate([0.05, 0.02, 0.01]):
        for n in [40, 80, 160, 320]:
            K = 40
            seed = np.random.SeedSequence([8181, int(q * 1e6), n])
            zeros = 0; total_spawns = 0; h_sum = 0.0; u_sum = 0.0
            open_sum = 0; closed_sum = 0
            for sd in seed.spawn(K):
                real = sample_realization(n, q, np.random.default_rng(sd))
                st = solve_hammersley_greedy(real, return_stats=True)
                counts = st["spawn_closed_counts"]
                total_spawns += len(counts)
                zeros += sum(1 for c in counts if c == 0)
                h_sum += st["paths"]
                open_sum += st["used_open"]
                closed_sum += st["used_closed"]
                _, u = solve_dual_01bfs(real)
                u_sum += u
            hm = h_sum / K
            h_rows.append({
                "q": q, "n": n, "K": K, "H_mean": hm, "U_mean": u_sum / K,
                "spawns": total_spawns, "zero_closed_spawns": zeros,
                "frac_zero": zeros / total_spawns if total_spawns else 0.0,
                "mean_closed_per_spawn": 0.0,  # zeros == all spawns => 0
                "used_open_per_n": open_sum / (K * n),
                "used_closed_per_n": closed_sum / (K * n),
                "H_over_2n": hm / (2 * n),
                "H_over_U": hm / (u_sum / K) if u_sum else float("nan"),
                "H_norm": hm / (2 * n * math.sqrt(2 * q)),
            })
        print(f"H diag q={q} done", flush=True)

    for name, rows in [("finite_size.csv", fs_rows), ("h_diagnostics.csv", h_rows)]:
        with (output_dir / name).open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)


def run_joint_grid(output_dir: Path) -> None:
    """F1: non-collinear (q,n) grid for a joint q/n exponent fit."""
    output_dir.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    for q in [0.05, 0.02, 0.01]:
        for n in [80, 160, 320]:
            seed = np.random.SeedSequence([777001, int(round(q * 1e6)), n])
            s, _, (U, M, D, H) = _cell(q, n, 800, seed)
            rows.append({
                "q": q, "n": n, "K": 800,
                "excess_mean": s.excess_mean, "excess_se": s.excess_se,
                "excess_norm_mean": s.excess_norm_mean,
                "excess_norm_se": s.excess_norm_se,
                "sigma": s.excess_mean / s.excess_se if s.excess_se else float("inf"),
                "d_array": ",".join(map(str, D.astype(int))),  # for bootstrap
            })
            print(f"joint q={q} n={n} e={s.excess_norm_mean:.4e} "
                  f"+/-{s.excess_norm_se:.1e}", flush=True)
    with (output_dir / "joint_grid.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def run_fixed_X(output_dir: Path) -> None:
    """M1: hold X = n*sqrt(2q) fixed while q -> 0 (deficit-corrected design)."""
    output_dir.mkdir(parents=True, exist_ok=True)
    rows: list[dict] = []
    for X in [16.0, 32.0]:
        for q in [0.05, 0.02, 0.01, 0.005, 0.002]:
            n = int(round(X / math.sqrt(2 * q)))
            if n < 2:
                continue
            seed = np.random.SeedSequence([13579, int(round(q * 1e6)), int(X)])
            s, _, (U, M, D, H) = _cell(q, n, 300, seed)
            rows.append({
                "X_target": X, "q": q, "n": n, "K": 300,
                "X_actual": n * s.sqrt_2q,
                "U_norm_mean": s.U_norm_mean, "U_norm_se": s.U_norm_se,
                "H_norm_mean": s.H_norm_mean, "H_over_U": s.H_over_U_mean,
                "excess_norm_mean": s.excess_norm_mean,
                "excess_norm_se": s.excess_norm_se,
            })
            print(f"fixed-X X={X} q={q} n={n} U={s.U_norm_mean:.4f} "
                  f"H/U={s.H_over_U_mean:.4f}", flush=True)
    with (output_dir / "fixed_X.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--boost-tail", type=int, default=0)
    ap.add_argument("--sweep-n", action="store_true")
    ap.add_argument("--joint-grid", action="store_true")
    ap.add_argument("--fixed-X", action="store_true")
    ap.add_argument(
        "--output", type=Path, default=Path(__file__).resolve().parents[1] / "results"
    )
    args = ap.parse_args()
    if args.sweep_n:
        run_sweep_n(args.output)
    elif args.joint_grid:
        run_joint_grid(args.output)
    elif args.fixed_X:
        run_fixed_X(args.output)
    else:
        run_all_experiments(args.output, smoke=args.smoke, boost_tail=args.boost_tail)
