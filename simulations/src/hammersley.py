"""Local/online discrete Hammersley greedy covering solver.

Row-by-row sweep from bottom to top. Maintains boolean edge-usage arrays
`used_R` (n-1, n) and `used_U` (n, n-1) representing the union of covering
paths. All closed G_n' edges must be used; open edges may be used to connect
closed edges into complete S->T paths. Uses nearest-particle "jump right"
requests computed in a right-to-left suffix pass plus BFS collision repair.

`return_stats=True` additionally returns per-spawn diagnostics (how many
closed edges each repair path newly covers), so the mechanism claim about the
greedy can be audited against the actual solver rather than a reimplementation.
"""

from collections import deque

import numpy as np

from lattice import GridRealization, boundary_masks, edge_in_graph


def solve_hammersley_greedy(
    real: GridRealization,
    return_edges: bool = False,
    return_stats: bool = False,
):
    """Return paths_count (plus, optionally, used edges and spawn statistics).

    With return_stats=True the (single) return value becomes a dict with keys
    'paths', 'used_R', 'used_U', 'spawn_closed_counts', 'used_open', 'used_closed'.
    The per-spawn closed counts record how many new closed edges each spawned
    repair path covers.
    """
    n = real.n
    if n == 2:
        used_R = np.zeros((1, 2), dtype=bool)
        used_U = np.zeros((2, 1), dtype=bool)
        used_U[0, 0] = not real.open_U[0, 0]  # (0,0)->(0,1)
        used_R[0, 0] = not real.open_R[0, 0]  # (0,0)->(1,0)
        h = int(used_U[0, 0]) + int(used_R[0, 0])
        if return_stats:
            closed = int((~real.open_U[0, 0]) + (~real.open_R[0, 0]))
            return {
                "paths": h,
                "used_R": used_R,
                "used_U": used_U,
                "spawn_closed_counts": [1] * closed,
                "used_open": 0,
                "used_closed": closed,
            }
        if return_edges:
            return h, used_R, used_U
        return h

    is_S, is_T = boundary_masks(n)
    oR = real.open_R.tolist()  # oR[x][y]
    oU = real.open_U.tolist()  # oU[x][y]

    used_R = [[False] * n for _ in range(n - 1)]  # used_R[x][y]
    used_U = [[False] * (n - 1) for _ in range(n)]  # used_U[x][y]
    paths_count = 0
    spawn_closed_counts: list[int] = []

    # Precompute G_n' membership once (edge_in_graph loops over masks each call).
    in_R = [[False] * n for _ in range(n - 1)]
    in_U = [[False] * (n - 1) for _ in range(n)]
    for x in range(n - 1):
        for y in range(n):
            in_R[x][y] = not (is_S[x, y] and is_S[x + 1, y]) and not (
                is_T[x, y] and is_T[x + 1, y]
            )
    for x in range(n):
        for y in range(n - 1):
            in_U[x][y] = not (is_S[x, y] and is_S[x, y + 1]) and not (
                is_T[x, y] and is_T[x, y + 1]
            )

    # Flat vertex id = x*n + y. Backward BFS along UNUSED edges to S.
    S_ids = {x * n + y for x in range(n) for y in range(n) if is_S[x, y]}
    parent: dict[int, tuple[int, int]] = {}  # child_id -> (parent_id, dir 0=R 1=U)
    q: deque[int] = deque()

    def spawn_path_to(tx: int, ty: int) -> int:
        """Spawn a path from S to (tx,ty) along unused edges; return #new closed edges."""
        nonlocal paths_count
        target_id = tx * n + ty
        parent.clear()
        q.clear()
        q.append(target_id)
        seen = {target_id}
        target = None
        while q:
            cid = q.popleft()
            if cid in S_ids:
                target = cid
                break
            cx, cy = divmod(cid, n)
            # predecessor via R: (cx-1, cy) -> (cx, cy)
            if cx > 0 and in_R[cx - 1][cy] and not used_R[cx - 1][cy]:
                pid = (cx - 1) * n + cy
                if pid not in seen:
                    seen.add(pid)
                    parent[pid] = (cid, 0)
                    q.append(pid)
            # predecessor via U: (cx, cy-1) -> (cx, cy)
            if cy > 0 and in_U[cx][cy - 1] and not used_U[cx][cy - 1]:
                pid = cx * n + (cy - 1)
                if pid not in seen:
                    seen.add(pid)
                    parent[pid] = (cid, 1)
                    q.append(pid)
        if target is None:
            raise RuntimeError(f"no unused backward path from ({tx},{ty}) to S")
        cur = target
        closed = 0
        while cur != target_id:
            nxt, direction = parent[cur]
            cx, cy = divmod(cur, n)
            if direction == 0:  # R edge (cx,cy)->(cx+1,cy)
                if not oR[cx][cy]:
                    closed += 1
                used_R[cx][cy] = True
            else:  # U edge (cx,cy)->(cx,cy+1)
                if not oU[cx][cy]:
                    closed += 1
                used_U[cx][cy] = True
            cur = nxt
        paths_count += 1
        return closed

    for y in range(0, n - 1):  # rows bottom to top, last row is y = n-2
        h_start = n - 2 if y == 0 else 0
        v_start = 0 if y == n - 2 else 1

        # Valid closed-edge demands on this row (indices x = 0..n-2).
        need_H = [x >= h_start and not oR[x][y] for x in range(n - 1)]
        need_V = [x >= v_start and not oU[x][y] for x in range(n - 1)]

        # Incoming particles from below at vertices (x, y), x = 0..n-2.
        in_below = [
            y > 0 and 1 <= x <= n - 2 and used_U[x][y - 1] for x in range(n - 1)
        ]

        # Right-to-left suffix demand: req[x] in {0,1}.
        req = [0] * n
        for x in range(n - 2, -1, -1):
            need_right = 1 if (need_H[x] or req[x + 1] > 0) else 0
            val = int(need_V[x]) + need_right - int(in_below[x])
            req[x] = 1 if val > 0 else 0

        # Left-to-right routing pass with collision repair.
        carrying = False
        for x in range(0, n - 1):
            avail = int(carrying) + int(in_below[x])
            need = int(need_H[x]) + int(need_V[x])

            while avail < need:
                spawn_closed_counts.append(spawn_path_to(x, y))
                avail += 1

            if avail == 2:
                used_U[x][y] = True
                used_R[x][y] = True
                carrying = True
            elif avail == 1:
                if need_H[x] and not need_V[x]:
                    used_R[x][y] = True
                    carrying = True
                elif need_V[x] and not need_H[x]:
                    used_U[x][y] = True
                    carrying = False
                elif x == 0 and y < n - 2:
                    # Cannot use S-S edge (0,y)->(0,y+1); must jump right.
                    used_R[x][y] = True
                    carrying = True
                elif req[x + 1] > 0:
                    # Hammersley nearest-particle jump right.
                    used_R[x][y] = True
                    carrying = True
                else:
                    used_U[x][y] = True
                    carrying = False
            else:  # avail == 0
                carrying = False

    used_R_arr = np.array(used_R, dtype=bool)
    used_U_arr = np.array(used_U, dtype=bool)
    if return_stats:
        used_open = int(
            (used_R_arr & real.open_R).sum() + (used_U_arr & real.open_U).sum()
        )
        used_closed = int(
            (used_R_arr & ~real.open_R).sum() + (used_U_arr & ~real.open_U).sum()
        )
        return {
            "paths": paths_count,
            "used_R": used_R_arr,
            "used_U": used_U_arr,
            "spawn_closed_counts": spawn_closed_counts,
            "used_open": used_open,
            "used_closed": used_closed,
        }
    if return_edges:
        return paths_count, used_R_arr, used_U_arr
    return paths_count
