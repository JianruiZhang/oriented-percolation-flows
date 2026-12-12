"""Verification Gate 1: lattice shapes, boundary counts, G_n' degree invariants."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lattice import boundary_masks, count_graph_edges, edge_in_graph, sample_realization


def test_shapes_and_extremes():
    rng = np.random.default_rng(1)
    for n in [2, 3, 5, 10, 20]:
        real = sample_realization(n, 0.0, rng)
        assert real.open_R.shape == (n - 1, n)
        assert real.open_U.shape == (n, n - 1)
        assert real.open_R.all() and real.open_U.all()
        real = sample_realization(n, 1.0, rng)
        assert not real.open_R.any() and not real.open_U.any()


def test_boundary_counts_and_degrees():
    for n in range(2, 16):
        is_S, is_T = boundary_masks(n)
        assert int(is_S.sum()) == 2 * n - 3
        assert int(is_T.sum()) == 2 * n - 1
        assert not np.any(is_S & is_T)
        out_S, in_T = count_graph_edges(n)
        assert out_S == 2 * n - 2, (n, out_S)
        assert in_T == 2 * n - 2, (n, in_T)
        for x in range(1, n - 1):
            for y in range(1, n - 1):
                indeg = 0
                outdeg = 0
                if edge_in_graph(is_S, is_T, x - 1, y, "R"):
                    indeg += 1
                if edge_in_graph(is_S, is_T, x, y - 1, "U"):
                    indeg += 1
                if edge_in_graph(is_S, is_T, x, y, "R"):
                    outdeg += 1
                if edge_in_graph(is_S, is_T, x, y, "U"):
                    outdeg += 1
                assert indeg == 2 and outdeg == 2, (n, x, y, indeg, outdeg)
        # For n >= 3: (0,0) has no outgoing edges; (n-1,n-1) has no incoming edges.
        # For n = 2 the two S->T edges (0,0)->(0,1) and (0,0)->(1,0) are kept.
        if n >= 3:
            assert not edge_in_graph(is_S, is_T, 0, 0, "R")
            assert not edge_in_graph(is_S, is_T, 0, 0, "U")
            assert not edge_in_graph(is_S, is_T, n - 2, n - 1, "R")
            assert not edge_in_graph(is_S, is_T, n - 1, n - 2, "U")


if __name__ == "__main__":
    test_shapes_and_extremes()
    test_boundary_counts_and_degrees()
    print("test_lattice: PASS")
