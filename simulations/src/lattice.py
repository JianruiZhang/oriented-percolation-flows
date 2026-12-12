"""Lattice sampling and boundary helpers for Task-1.

Coordinates are always (x, y), x = horizontal (0 = left), y = vertical (0 = bottom).
Right edges are indexed open_R[x, y], (x, y) -> (x+1, y), shape (n-1, n).
Up edges are indexed open_U[x, y], (x, y) -> (x, y+1), shape (n, n-1).
"""

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True)
class GridRealization:
    n: int
    q: float
    open_R: np.ndarray  # shape (n - 1, n), dtype bool
    open_U: np.ndarray  # shape (n, n - 1), dtype bool


def sample_realization(n: int, q: float, rng: np.random.Generator) -> GridRealization:
    """Sample an i.i.d. bond percolation realization.

    Using >= q guarantees exact behavior at q=0 (all open) and q=1 (all closed).
    """
    if n < 2:
        raise ValueError("n must be >= 2")
    if not (0.0 <= q <= 1.0):
        raise ValueError("q must lie in [0, 1]")
    return GridRealization(
        n=n,
        q=q,
        open_R=rng.random((n - 1, n)) >= q,
        open_U=rng.random((n, n - 1)) >= q,
    )


def boundary_masks(n: int) -> tuple[np.ndarray, np.ndarray]:
    """Return is_S, is_T boolean masks of shape (n, n).

    S = {(0,y): 0<=y<=n-2} U {(x,0): 1<=x<=n-2}     (size 2n-3)
    T = {(x,n-1): 0<=x<=n-1} U {(n-1,y): 0<=y<=n-2} (size 2n-1)
    """
    if n < 2:
        raise ValueError("n must be >= 2")
    is_S = np.zeros((n, n), dtype=bool)
    is_S[0, : n - 1] = True
    is_S[1 : n - 1, 0] = True
    is_T = np.zeros((n, n), dtype=bool)
    is_T[:, n - 1] = True
    is_T[n - 1, : n - 1] = True
    return is_S, is_T


def edge_in_graph(is_S: np.ndarray, is_T: np.ndarray, x: int, y: int, direction: str) -> bool:
    """Whether edge (x,y)->(x+1,y) or (x,y)->(x,y+1) survives pruning in G_n'."""
    n = is_S.shape[0]
    if direction == "R":
        if x >= n - 1:
            return False
        return not (is_S[x, y] and is_S[x + 1, y]) and not (is_T[x, y] and is_T[x + 1, y])
    if direction == "U":
        if y >= n - 1:
            return False
        return not (is_S[x, y] and is_S[x, y + 1]) and not (is_T[x, y] and is_T[x, y + 1])
    raise ValueError("direction must be 'R' or 'U'")


def graph_edge_masks(n: int) -> tuple[np.ndarray, np.ndarray]:
    """Return boolean masks of G_n' edges: in_R (n-1, n), in_U (n, n-1)."""
    is_S, is_T = boundary_masks(n)
    in_R = np.zeros((n - 1, n), dtype=bool)
    in_U = np.zeros((n, n - 1), dtype=bool)
    for x in range(n - 1):
        for y in range(n):
            in_R[x, y] = edge_in_graph(is_S, is_T, x, y, "R")
    for x in range(n):
        for y in range(n - 1):
            in_U[x, y] = edge_in_graph(is_S, is_T, x, y, "U")
    return in_R, in_U


def count_graph_edges(n: int) -> tuple[int, int]:
    """Count edges leaving S and entering T (both must equal 2n-2)."""
    is_S, is_T = boundary_masks(n)
    out_S = 0
    in_T = 0
    for x in range(n):
        for y in range(n):
            if is_S[x, y]:
                if x < n - 1 and edge_in_graph(is_S, is_T, x, y, "R"):
                    out_S += 1
                if y < n - 1 and edge_in_graph(is_S, is_T, x, y, "U"):
                    out_S += 1
            if is_T[x, y]:
                if x > 0 and edge_in_graph(is_S, is_T, x - 1, y, "R"):
                    in_T += 1
                if y > 0 and edge_in_graph(is_S, is_T, x, y - 1, "U"):
                    in_T += 1
    return out_S, in_T
