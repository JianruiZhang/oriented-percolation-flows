# High-Density Oriented Percolation Flows and the Discrete Hammersley Process

**Author:** Jianrui Zhang  
**Preprint:** arXiv:[TODO: arXiv ID] (`math.PR`)  
**License:** MIT

This repository accompanies the manuscript *"High-Density Oriented Percolation Flows and the Discrete Hammersley Process"* (`paper.md`), which resolves the 2004 Aldous–Lenderman conjecture on maximum edge-disjoint flows in high-density oriented bond percolation on the square lattice. It contains the complete, `sorry`-free **Lean 4.36.0** formalization of the main theorems (`lean_proof/`) and the exact Python simulation suite (`simulations/`).

---

## Problem Statement and Main Results

Let $G_n'$ be the directed square lattice on $\{0,\dots,n-1\}^2$ with upward and rightward edges, with all edges having both endpoints in the lower-left source boundary $S_n$ or both endpoints in the upper-right sink boundary $T_n$ deleted. Declare each edge of $G_n'$ independently **open** with probability $p = 1 - q$ and **closed** with probability $q \in (0,1)$. Define:

- $V(n,p)$: the maximum number of edge-disjoint open oriented paths from $S_n$ to $T_n$ in $G_n'$;
- $U(n,p) = (2n - 2) - V(n,p)$: the minimum number of edge-disjoint oriented paths from $S_n$ to $T_n$ covering all closed edges;
- $M(n,q) \le U(n,1-q)$: the monotone Bernoulli edge last-passage percolation (LPP) maximum over down-right dual paths.

The paper establishes:

- **Theorem 1.1 (Resolution of the Aldous–Lenderman Conjecture):** For every $p \in [0,1]$, the asymptotic normalized throughput $v(p) := \lim_{n\to\infty} \mathbb{E}[V(n,p)]/(2n)$ exists, and
  $$\lim_{q \downarrow 0} \frac{1 - v(1 - q)}{\sqrt{2q}} = 1.$$
- **Theorem 1.2 (Exponential Upper-Tail Concentration):** For every $\varepsilon \in (0, 0.01)$, there exist constants $q_0(\varepsilon) > 0$ (scaling polynomially as $\Omega(\varepsilon^6 / \log^2(1/\varepsilon))$ via the Section 5 martingale-peeling proof) and $c(\varepsilon) > 0$ such that for all $q \in (0, q_0(\varepsilon))$ and all $n \ge n_0(\varepsilon, q)$,
  $$\mathbb{P}\!\Bigl(U(n, 1-q) \ge (1 + 20\varepsilon)\cdot 2n\sqrt{2q}\Bigr) \le 4\,e^{-c(\varepsilon) n\sqrt{q}}.$$
- **Corollary 1.3 (Monotone Edge-LPP Asymptotic and Vanishing Relative Excess):** For every $q \in [0,1]$, $\mu_{\mathrm{LPP}}(q) := \lim_{n\to\infty} \mathbb{E}[M(n,q)]/n$ exists, and
  $$\lim_{q \downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{\sqrt{2q}} = 2, \qquad \lim_{q \downarrow 0} \frac{1}{\sqrt{2q}} \lim_{n \to \infty} \frac{\mathbb{E}[U(n, 1-q) - M(n,q)]}{2n} = 0.$$

---

## Repository Layout

```text
.
├── README.md
├── .gitignore
├── paper.md               # Full strengthened manuscript (Markdown + LaTeX math)
├── lean_proof/            # Complete Lean 4.36.0 + Mathlib formalization (Sections 1–5)
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── Defs.lean          # Core graph, flow, dual walk, and probability definitions
│   ├── Foundations.lean   # Section 2: complement identity, planar duality, existence of v(p)
│   ├── LowerBound.lean    # Section 3: superadditivity, good-site coupling, Poissonization
│   ├── PeierlsSlabs.lean  # Section 4: coarse-grained Peierls and modular slab reduction
│   ├── RuleBBH.lean       # Section 5: anisotropic Rule BBH, Burke's theorem, martingale peeling
│   └── Main.lean          # Top-level Theorems 1.1, 1.2, Corollary 1.3, and #print axioms
└── simulations/           # Exact Python solvers, tests, and committed Monte Carlo CSVs
    ├── src/
    ├── tests/
    └── results/
```

---

## Lean 4.36.0 Verification

The complete proofs of Theorems 1.1–1.2 and Corollary 1.3 (Sections 1–5 of `paper.md`) are formally verified in **Lean 4.36.0** with Mathlib, with zero `sorry`, `admit`, `opaque`, `unsafe`, or `native_decide` declarations.

### Axiom Audit (`#print axioms`)

Running `lake env lean Main.lean` produces:

```text
'Hammersley.theorem_1_1' depends on axioms: [propext, Classical.choice, vershik_kerov_aldous_diaconis, Quot.sound]
'Hammersley.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hammersley.corollary_1_3' depends on axioms: [propext, Classical.choice, vershik_kerov_aldous_diaconis, Quot.sound]
```

- `Hammersley.theorem_1_2` (the entire upper-tail exponential concentration bound) depends **only** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]`.
- `Hammersley.theorem_1_1` and `Hammersley.corollary_1_3` additionally depend **only** on a single explicitly declared classical theorem, `vershik_kerov_aldous_diaconis` (`LowerBound.lean`), stating the Vershik–Kerov / Aldous–Diaconis limit $\lim_{m\to\infty}\mathbb{E}[L_{\mathrm{Pois}}(m)]/m = 2$.

### Build Instructions

Install [elan](https://github.com/leanprover/elan), then run:

```bash
cd lean_proof
lake exe cache get
lake build
lake env lean Main.lean
```

---

## Numerical Simulations

The `simulations/` directory implements exact $O(n^2)$ dual $0$–$1$ BFS for $V(n,p)$ and $U(n,p)$, exact dynamic programming for $M(n,q)$, primal Edmonds–Karp cross-validation, and the local greedy Hammersley baseline.

### Requirements

- Python 3.10+
- `numpy` (and `pytest` to run the test suite)

### Running Tests and Reproducing Tables

From the `simulations/` directory:

```bash
# Unit tests and primal-vs-dual smoke check
pytest tests/
python tests/smoke_check.py

# Reproduce committed Monte Carlo datasets (all seeds are deterministic)
python src/experiments.py --boost-tail 2000   # results/trials.csv, results/summary.csv
python src/experiments.py --sweep-n           # results/finite_size.csv, results/h_diagnostics.csv
python src/experiments.py --joint-grid        # results/joint_grid.csv (Table 2)
python src/experiments.py --fixed-X           # results/fixed_X.csv (Table 1)

# Recompute statistical summaries and regenerate results/analysis.json & results/REPORT.md
python src/analysis.py
```

---

## AI Assistance Disclosure

In the interest of transparency regarding AI-assisted mathematical research:

- Numerical simulations and the lower bound (Section 3) were developed with **Hy4 Flash** and **DeepSeek V4.1 Flash 1017**.
- The upper bound (Sections 4–5 and Appendix A), manuscript preparation, and the complete Lean 4 formalization were developed with **Gemini 4 Hydrogen** and **Gemini 4 Neon**.
- Every step of the main mathematical proofs (Sections 1–5) was mechanically checked by the Lean 4.36.0 kernel.
