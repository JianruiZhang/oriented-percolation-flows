"""Exact solvers for Task-1.

1. solve_primal_maxflow : primal scipy max-flow (reference verifier).
2. solve_dual_01bfs     : planar dual integer 0-1 BFS, O(n^2), returns V and U.
3. solve_monotone_dp    : maximum closed-edge count on a monotone down-right dual path.

CRITICAL: backward (up/left) dual edges have weight 0, not 1.
"""

from collections import deque

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

from lattice import GridRealization, boundary_masks


def solve_primal_maxflow(real: GridRealization) -> tuple[int, int]:
    """Return (V, U) via scipy.sparse.csgraph.maximum_flow."""
    n = real.n
    is_S, is_T = boundary_masks(n)
    s_sup = n * n
    t_sup = n * n + 1
    rows: list[int] = []
    cols: list[int] = []
    caps: list[int] = []

    for x in range(n):
        for y in range(n):
            vid = x * n + y
            if is_S[x, y]:
                rows.append(s_sup)
                cols.append(vid)
                caps.append(4)
            if is_T[x, y]:
                rows.append(vid)
                cols.append(t_sup)
                caps.append(4)

    for x in range(n - 1):
        for y in range(n):
            # Skip S-S and T-T edges (they are removed from G_n').
            if (is_S[x, y] and is_S[x + 1, y]) or (is_T[x, y] and is_T[x + 1, y]):
                continue
            if real.open_R[x, y]:
                rows.append(x * n + y)
                cols.append((x + 1) * n + y)
                caps.append(1)
    for x in range(n):
        for y in range(n - 1):
            if (is_S[x, y] and is_S[x, y + 1]) or (is_T[x, y] and is_T[x, y + 1]):
                continue
            if real.open_U[x, y]:
                rows.append(x * n + y)
                cols.append(x * n + y + 1)
                caps.append(1)

    graph = csr_matrix((caps, (rows, cols)), shape=(n * n + 2, n * n + 2), dtype=np.int32)
    res = maximum_flow(graph, s_sup, t_sup)
    V = int(res.flow_value)
    return V, 2 * n - 2 - V


def solve_dual_01bfs(real: GridRealization) -> tuple[int, int]:
    """Return (V, U) via integer 0-1 BFS on the planar dual.

    Dual nodes (u, v) flattened as idx = u*n + v.
    Start = (0, n-1) -> idx n-1; goal = (n-1, 0) -> idx (n-1)*n.
    RIGHT/DOWN dual edges have weight 1_open(e) in {0,1}; LEFT/UP have weight 0.
    """
    n = real.n
    N = n * n
    INF = 10**9
    start = n - 1
    goal = (n - 1) * n

    oR = real.open_R.tolist()  # oR[x][y]
    oU = real.open_U.tolist()  # oU[x][y]

    dist = [INF] * N
    dist[start] = 0
    dq: deque[int] = deque([start])
    # Stale-entry guard: each node may be relaxed from both a 0-edge and a 1-edge.
    # We rely on dist[] checks; 0-1 BFS is correct even with duplicates.
    while dq:
        idx = dq.popleft()
        d = dist[idx]
        u, v = divmod(idx, n)

        # --- Interior forward edges (weight 1_open). ---
        # RIGHT: (u,v)->(u+1,v) crosses primal UP edge e_U(u, v-1),
        # allowed when 1 <= u <= n-2 and 1 <= v <= n-1.
        if 1 <= u <= n - 2 and 1 <= v <= n - 1:
            ni = idx + n
            w = 1 if oU[u][v - 1] else 0
            nd = d + w
            if nd < dist[ni]:
                dist[ni] = nd
                if w == 0:
                    dq.appendleft(ni)
                else:
                    dq.append(ni)
        # DOWN: (u,v)->(u,v-1) crosses primal RIGHT edge e_R(u-1, v-1),
        # allowed when 1 <= u <= n-1 and 2 <= v <= n-1.
        if 1 <= u <= n - 1 and 2 <= v <= n - 1:
            ni = idx - 1
            w = 1 if oR[u - 1][v - 1] else 0
            nd = d + w
            if nd < dist[ni]:
                dist[ni] = nd
                if w == 0:
                    dq.appendleft(ni)
                else:
                    dq.append(ni)

        # --- Interior backward edges (weight 0). ---
        # LEFT: (u,v)->(u-1,v), allowed when 2 <= u <= n-1, 1 <= v <= n-1.
        if 2 <= u <= n - 1 and 1 <= v <= n - 1:
            ni = idx - n
            if d < dist[ni]:
                dist[ni] = d
                dq.appendleft(ni)
        # UP: (u,v)->(u,v+1), allowed when 1 <= u <= n-1, 1 <= v <= n-2.
        if 1 <= u <= n - 1 and 1 <= v <= n - 2:
            ni = idx + 1
            if d < dist[ni]:
                dist[ni] = d
                dq.appendleft(ni)

        # --- Boundary entry / exit. ---
        # Start face (0,n-1) -> (1,n-1) crosses e_U(0,n-2), weight 1_open.
        if idx == start:
            ni = n + (n - 1)  # (1, n-1)
            w = 1 if oU[0][n - 2] else 0
            if d + w < dist[ni]:
                dist[ni] = d + w
                if w == 0:
                    dq.appendleft(ni)
                else:
                    dq.append(ni)
        # (n-1,1) -> goal (n-1,0) crosses e_R(n-2,0), weight 1_open.
        if u == n - 1 and v == 1:
            ni = goal
            w = 1 if oR[n - 2][0] else 0
            if d + w < dist[ni]:
                dist[ni] = d + w
                if w == 0:
                    dq.appendleft(ni)
                else:
                    dq.append(ni)

    V = int(dist[goal])
    if V >= INF:
        raise RuntimeError("dual graph is disconnected from start to goal")
    return V, 2 * n - 2 - V


def solve_monotone_dp(real: GridRealization) -> int:
    """Maximum closed-edge count along a monotone down-right dual path.

    dp[1][n-1] = c(e_U(0,n-2)),
    dp[u][v]   = max(dp[u-1][v] + c(e_U(u-1,v-1)), dp[u][v+1] + c(e_R(u-1,v))),
    M = dp[n-1][1] + c(e_R(n-2,0)).
    """
    n = real.n
    if n == 2:
        # Only two edges: e_U(0,0) and e_R(0,0), both closed count.
        return int(not real.open_U[0, 0]) + int(not real.open_R[0, 0])

    cR = (~real.open_R).astype(np.int8).tolist()  # cR[x][y], x in [0,n-2], y in [0,n-1]
    cU = (~real.open_U).astype(np.int8).tolist()  # cU[x][y], x in [0,n-1], y in [0,n-2]
    NEG = -10**9
    dp = [[NEG] * n for _ in range(n)]
    dp[1][n - 1] = cU[0][n - 2]
    for u in range(1, n):
        for v in range(n - 1, 0, -1):
            if u == 1 and v == n - 1:
                continue
            best = NEG
            if u > 1:
                cand = dp[u - 1][v] + cU[u - 1][v - 1]
                if cand > best:
                    best = cand
            if v < n - 1:
                cand = dp[u][v + 1] + cR[u - 1][v]
                if cand > best:
                    best = cand
            dp[u][v] = best
    return dp[n - 1][1] + cR[n - 2][0]
