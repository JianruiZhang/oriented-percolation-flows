"""Flow-conservation and closed-edge coverage verifier for Hammersley outputs."""

import numpy as np

from lattice import GridRealization, boundary_masks, edge_in_graph


def verify_covering_flow(
    real: GridRealization,
    used_R: np.ndarray,
    used_U: np.ndarray,
    paths_count: int,
) -> None:
    """Assert every invariant from SPEC.md Section 6.2.

    Raises AssertionError on the first violation.
    """
    n = real.n
    is_S, is_T = boundary_masks(n)
    assert used_R.shape == (n - 1, n)
    assert used_U.shape == (n, n - 1)

    # 1. No forbidden S-S or T-T edges are used.
    for x in range(n - 1):
        for y in range(n):
            if used_R[x, y]:
                assert edge_in_graph(is_S, is_T, x, y, "R"), ("forbidden R", n, x, y)
    for x in range(n):
        for y in range(n - 1):
            if used_U[x, y]:
                assert edge_in_graph(is_S, is_T, x, y, "U"), ("forbidden U", n, x, y)

    # 2. Every closed edge in G_n' is marked used.
    for x in range(n - 1):
        for y in range(n):
            if edge_in_graph(is_S, is_T, x, y, "R") and not real.open_R[x, y]:
                assert used_R[x, y], ("uncovered closed R", n, x, y)
    for x in range(n):
        for y in range(n - 1):
            if edge_in_graph(is_S, is_T, x, y, "U") and not real.open_U[x, y]:
                assert used_U[x, y], ("uncovered closed U", n, x, y)

    # 3. Flow conservation: in_deg=0 on S, out_deg=0 on T, interior balanced.
    in_deg = np.zeros((n, n), dtype=np.int32)
    out_deg = np.zeros((n, n), dtype=np.int32)
    for x in range(n - 1):
        for y in range(n):
            if used_R[x, y]:
                out_deg[x, y] += 1
                in_deg[x + 1, y] += 1
    for x in range(n):
        for y in range(n - 1):
            if used_U[x, y]:
                out_deg[x, y] += 1
                in_deg[x, y + 1] += 1

    for x in range(n):
        for y in range(n):
            if is_S[x, y]:
                assert in_deg[x, y] == 0, ("in_deg on S", n, x, y, in_deg[x, y])
            if is_T[x, y]:
                assert out_deg[x, y] == 0, ("out_deg on T", n, x, y, out_deg[x, y])
            if not is_S[x, y] and not is_T[x, y]:
                assert in_deg[x, y] == out_deg[x, y], (
                    "interior imbalance", n, x, y, in_deg[x, y], out_deg[x, y]
                )

    out_of_S = int(sum(out_deg[x, y] for x in range(n) for y in range(n) if is_S[x, y]))
    into_T = int(sum(in_deg[x, y] for x in range(n) for y in range(n) if is_T[x, y]))
    assert out_of_S == into_T == paths_count, (out_of_S, into_T, paths_count)
