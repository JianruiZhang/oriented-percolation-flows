# High-Density Oriented Percolation Flows and the Discrete Hammersley Process

**Jianrui Zhang**  
Clinical Research and Development, Jiangsu Hengrui Pharmaceuticals Co., Ltd., Shanghai, China, 200135  
`zhan1783@msu.edu`

## Abstract

We prove a 2004 conjecture of David Aldous and Jason Lenderman on maximum edge-disjoint flows in high-density oriented bond percolation on the square lattice. Let $G_n'$ be the directed lattice on $\{0,\dots,n-1\}^2$ with upward and rightward edges, deleted along the lower-left source boundary $S_n$ and upper-right sink boundary $T_n$, where each surviving edge is independently open with probability $p = 1 - q$ and closed with probability $q \in (0,1)$. Let $V(n,p)$ denote the maximum number of edge-disjoint open oriented paths from $S_n$ to $T_n$, and let $U(n,p) = (2n-2) - V(n,p)$ denote the minimum number of edge-disjoint oriented paths covering all closed edges. We establish the existence of the asymptotic throughput $v(p) := \lim_{n\to\infty} \mathbb{E}[V(n,p)]/(2n)$ and prove that

$$
\lim_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} = 1.
$$

We also establish an exponential upper-tail large deviation bound for $U(n,1-q)$, the matching low-density asymptotic $\mu_{\mathrm{LPP}}(q) \sim 2\sqrt{2q}$ for monotone Bernoulli edge last-passage percolation $M(n,q)$, and the vanishing of the relative non-monotone dual excess $\mathbb{E}[U(n,1-q) - M(n,q)]/(2n) = o(\sqrt{q})$ as $n\to\infty$ followed by $q\downarrow 0$.

The lower bound combines planar max-flow/min-cut duality, general anti-diagonal superadditivity of $M(n,q)$, and a Lipschitz-transported Poissonization coupling to the continuum Hammersley longest increasing subsequence problem. The upper bound—the core bottleneck due to non-monotone backward dual excursions, strict capacity-$1$ edge-disjointness, and the order of limits $n\to\infty$ before $q\downarrow 0$—is proved via a modular macro-architecture combining a coarse-grained Peierls a priori bound on backward steps with a pigeonhole slab decomposition. We provide two independent proofs of the local rectangular moment generating function bound feeding into this framework: a primary primal proof via an anisotropic stationary Bernoulli–Bernoulli discrete Hammersley process and backward-sweep martingale peeling (realizing Aldous and Lenderman's heuristic directly without poles or chain routing, and yielding a polynomial threshold in $\varepsilon$), and an alternative dual proof (Appendix A) via anisotropic geometric last-passage percolation and Dilworth's theorem. We conclude with structural properties of the global discrete Hammersley flow, exact computational experiments illustrating finite-size scaling and $\Theta(q^2)$ saturation of the non-monotone excess, and open problems.

**Keywords:** oriented percolation, maximum flows, planar duality, discrete Hammersley process, Burke's theorem, last-passage percolation, Peierls argument.  
**MSC 2020:** 60K35, 82B43, 05C21, 60C05.

---

## 1. Introduction and Main Results

### 1.1 Model and Main Theorems

For an integer $n \ge 1$, let $G_n = (V_n, E_n)$ be the directed finite square lattice with vertex set $V_n := \{0, \dots, n-1\}^2$ and directed edges oriented upward, $(x,y) \to (x,y+1)$, and rightward, $(x,y) \to (x+1,y)$. For $n \ge 2$, partition the boundary $\partial V_n$ into the lower-left **source set** $S_n$ and the upper-right **sink set** $T_n$:

$$
\begin{aligned}
S_n &:= \{(0,y) : 0 \le y \le n-2\} \cup \{(x,0) : 1 \le x \le n-2\}, \\
T_n &:= \{(x,n-1) : 0 \le x \le n-1\} \cup \{(n-1,y) : 0 \le y \le n-2\}.
\end{aligned}
\tag{1.1}
$$

(For $n=1$, set $S_1 := \varnothing$ and $T_1 := \{(0,0)\}$.) Let $G_n'$ be obtained from $G_n$ by deleting all edges with both endpoints in $S_n$ or both endpoints in $T_n$. Every interior vertex $(x,y) \in \{1,\dots,n-2\}^2$ has in-degree $2$ and out-degree $2$ in $G_n'$, and the number of edges leaving $S_n$ is $K := |d^+(S_n)| = 2n-2$.

Fix $p \in [0,1]$ and set $q := 1 - p$. Declare each edge of $G_n'$ independently **open** with probability $p$ and **closed** with probability $q$, writing $F \subseteq E(G_n')$ for the random set of closed edges and $O := E(G_n') \setminus F$ for the set of open edges. Define:
- $V(n,p)$: the maximum number of edge-disjoint open oriented paths in $G_n'$ from $S_n$ to $T_n$;
- $U(n,p)$: the minimum number of edge-disjoint oriented paths in $G_n'$ from $S_n$ to $T_n$ whose union covers $F$.

As we prove in Section 2, $V(n,p) + U(n,p) = 2n - 2$ holds deterministically for every colouring, restoring the deleted boundary edges inside $S_n$ and $T_n$ leaves $V(n,p)$ unchanged, and the limiting normalized throughput

$$
v(p) := \lim_{n \to \infty} \frac{\mathbb{E}[V(n,p)]}{2n} \in [0, 1], \qquad 1 - v(p) = \lim_{n \to \infty} \frac{\mathbb{E}[U(n,p)]}{2n}
\tag{1.2}
$$

exists for every $p \in [0,1]$. By oriented bond percolation theory [Dur84, BG90] and standard supercritical flow/renormalization arguments, $v(p) = 0$ for $p \le p_c$ (where $p_c \approx 0.6447$ is the critical threshold of oriented bond percolation on $\mathbb{Z}^2$) and $v(p) > 0$ for $p > p_c$.

In 2004, David Aldous and Jason Lenderman [AL04] studied the high-density regime $p \uparrow 1$ ($q \downarrow 0$) and conjectured that $1 - v(1-q) \sim \sqrt{2q}$. Our main result resolves this conjecture.

**Theorem 1.1 (Resolution of the Aldous–Lenderman Conjecture).** *For every $p \in [0,1]$, the limit $v(p) := \lim_{n\to\infty} \mathbb{E}[V(n,p)]/(2n)$ exists. Moreover,*

$$
\lim_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} = 1.
\tag{1.3}
$$

The upper bound in Theorem 1.1 follows from a quantitative exponential upper-tail concentration inequality.

**Theorem 1.2 (Exponential Upper-Tail Concentration).** *For every $\varepsilon \in (0, 0.01)$, there exist constants $q_0(\varepsilon) > 0$ and $c(\varepsilon) > 0$ such that for every $q \in (0, q_0(\varepsilon))$ and every*

$$
n \ge n_0(\varepsilon, q) := \max\!\left(\frac{10 L}{\varepsilon},\; \frac{\log L}{\varepsilon^2 \sqrt{2q}}\right), \qquad L := \left\lfloor \frac{m}{\sqrt{2q}} \right\rfloor, \qquad m := \left\lceil \frac{100}{\varepsilon^2} \log\frac{500}{\varepsilon} \right\rceil,
$$

*one has*

$$
\mathbb{P}\!\Bigl(U(n, 1-q) \ge (1 + 20\varepsilon)\cdot 2n\sqrt{2q}\Bigr) \le 4\, e^{-c(\varepsilon) n \sqrt{q}}.
\tag{1.4}
$$

By planar duality (Section 2), $U(n, 1-q)$ equals the maximum score over all (possibly non-monotone) dual walks from top-left to bottom-right, where forward crossings of closed primal edges score $+1$, forward open crossings score $0$, and backward crossings score $-1$. Restricting to **monotone** (right/down only) dual walks yields the Bernoulli edge last-passage percolation (LPP) variable $M(n,q) \le U(n,1-q)$. Combining Theorems 1.1 and 1.2 with the superadditivity of $M(n,q)$ established in Section 3 immediately gives the following corollary.

**Corollary 1.3 (Monotone Edge-LPP Asymptotic and Vanishing Relative Non-Monotone Excess).** *For every $q \in [0,1]$, the limit $\mu_{\mathrm{LPP}}(q) := \lim_{n\to\infty} \mathbb{E}[M(n,q)]/n$ exists. Moreover,*

$$
\lim_{q \downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{\sqrt{2q}} = 2 \qquad \text{and} \qquad \lim_{q \downarrow 0} \frac{1}{\sqrt{2q}} \lim_{n \to \infty} \frac{\mathbb{E}[U(n,1-q) - M(n,q)]}{2n} = 0.
\tag{1.5}
$$

**Remark 1.1 (On the informal heuristic of [AL04]).** *In the informal scaling heuristic on the open-problem webpage [AL04], Aldous noted that at spatial scale $n \sim q^{-1/2}$ the closed edges (intensity $q$ horizontal plus $q$ vertical, total intensity $2q$) resemble a planar Poisson point process of rate $2q$. The webpage contains two minor algebraic slips: writing $U^*(n,\delta) \stackrel{d}{=} U^*(\delta^{-1/2}n, 1)$ instead of $U^*(\delta^{1/2}n, 1)$, and writing $U^*(m,1) = (1+o(1))m$ instead of $(2+o(1))m$ (the Vershik–Kerov / Aldous–Diaconis constant [VK77, AD95]). Because $2\sqrt{2q}\,n / (2n) = \sqrt{2q}$, the two slips cancel and the conjectured limit (1.3) is exact.*

### 1.2 Core Obstacles, Proof Overview, and Related Literature

While the lower bound $\liminf_{q\downarrow 0}(1-v(1-q))/\sqrt{2q} \ge 1$ is accessible by restricting to monotone dual paths $M(n,q)$, applying block superadditivity, and coupling to the continuum Poisson longest increasing subsequence problem (Section 3), the matching upper bound $\limsup_{q\downarrow 0}(1-v(1-q))/\sqrt{2q} \le 1$ faces three intertwined obstacles:

1. **Non-monotone backward dual excursions:** In oriented percolation, planar max-flow/min-cut does not reduce to monotone LPP. A dual cut may take backward (left/up) steps at penalty $-1$ to harvest extra closed edges. Even on $G_4'$, non-monotone cuts strictly beat every monotone cut on $480/16{,}384 \approx 2.93\%$ of colourings (Remark 2.1), and numerically $\mathbb{E}[U - M]/(2n)$ saturates at a positive $\Theta(q^2)$ constant as $n\to\infty$ (Section 6.2). Worse still, a naive local cluster-counting bound must rule out long-range backward excursions that pay a few $-1$ penalties to jump onto a richer distant trajectory.
2. **Strict capacity-$1$ edge-disjointness:** Any primal covering flow must respect edge capacity $1$ ($g(e) \in \{0,1\}$) and exact conservation at every interior vertex. As we show in Section 6.1, a stationary discrete Hammersley sweep on $G_n'$ has exact expected flux $\le 2n\sqrt{2q}$ but misses closed edges at density $\Theta(q^{3/2})$ per unit area due to capacity-$1$ collisions; spawning an unmerged global repair path per collision incurs normalized excess $\Theta(n q^{3/2}) \to \infty$ as $n \to \infty$.
3. **Order of limits ($n \to \infty$ before $q \downarrow 0$):** Because $v(1-q)$ is defined by taking $n \to \infty$ at fixed $q > 0$, any upper bound must deliver exponential decay in $n\sqrt{q}$ uniformly in $n \ge n_0(\varepsilon, q)$ for each fixed small $q$, with zero interchange of limits.

**Proof architecture.** To overcome all three obstacles simultaneously, we decouple the upper bound into a **global macro-architecture** (Section 4) and a **local rectangular MGF engine** (Section 5 and Appendix A):
- First, a **coarse-grained Peierls argument** at scale $L_0 = \lfloor q^{-1/2}\rfloor$ (Proposition 4.2) proves that with probability $1 - 2e^{-c_0 n\sqrt{q}}$, every dual walk with positive score takes at most $C_0 n\sqrt{q}$ backward steps ($C_0 = 1000$).
- Second, partitioning the anti-diagonal coordinate $\tau(i,j) = i-j$ into slabs of width $L = \lfloor m/\sqrt{2q}\rfloor$, the pigeonhole principle selects an offset $a^* \in \{0,\dots,L-1\}$ with few backward crossings across slab boundaries. Slabs with no boundary crossings and at most $\delta L$ internal backward steps (**Type 1**) are enclosed in rounded bounding rectangles $\widehat R_j$ of semi-perimeter $\le (1+6\delta)L$ whose edge sets are pairwise disjoint whenever $|j'-j|\ge 2$, and exactness of the dual flow potential gives $\operatorname{score}(W_j) \le U(\widehat R_j)$ (Lemma 4.1). Maximal runs of remaining (**Type 2**) slabs have total length $O_\delta(n\sqrt{q})$ and are controlled by a Chernoff bound. Contiguous sequential skeleton counting avoids any $n$-dependent entropy factors, and even/odd Cauchy–Schwarz reduces Theorem 1.2 to a single local rectangular MGF bound (Proposition 4.3).
- Third, we give **two independent proofs** of this local rectangular MGF bound:
  1. **Primary primal proof (Section 5):** We run an **anisotropic stationary Bernoulli–Bernoulli discrete Hammersley process** (Rule BBH, the anisotropic extension of Model 1 of Basdevant–Enriquez–Gerin–Gouéré [BEEG16]) locally on each rectangle $G(\widehat R)$. A four-line anisotropic Burke identity yields an exact **Binomial** MGF bound with no geometric poles and no aspect-ratio floor, while a deterministic path-length occupancy bound and backward-sweep martingale peeling control uncovered closed edges directly—bypassing Dilworth's theorem and explicit chain routing entirely and yielding a **polynomial** local threshold $q_{\mathrm{loc}}(\varepsilon) = \Omega(\varepsilon^6 / \log^2(1/\varepsilon))$.
  2. **Alternative dual/LPP proof (Appendix A):** We dominate $M(\widehat R)$ by an anisotropic stationary **Geometric** LPP via a two-level Burke induction on output increments, and prove a **No-Collision Exactness Lemma** ($U(\widehat R) = M(\widehat R)$ off an event of probability $\le 15m^3\sqrt{q}$) via Dilworth's theorem and explicit gap-$3$ edge-disjoint routing.

**Related literature.** Our problem sits at the confluence of four probability streams:
- *Percolation flows and planar duality:* Grimmett and Kesten [GK84], Kesten [Kes87], and the monograph of Auffinger, Damron, and Hanson [ADH17] establish max-flow/min-cut duality and existence of flow constants in unoriented first-passage percolation; in oriented lattices, the orientation constraint introduces negative-weight backward dual steps.
- *Continuum Hammersley process and longest increasing subsequences:* Hammersley [Ham72], Logan and Shepp [LS77], Vershik and Kerov [VK77], Aldous and Diaconis [AD95], Groeneboom [Gro01], and Cator and Groeneboom [CG05] developed the hydrodynamic and stationary-process theory of the continuum limit.
- *Discrete Hammersley processes and Burke's theorem:* Seppäläinen [Sep97, Sep98], Ferrari and Martin [FM06], and Basdevant, Enriquez, Gerin, and Gouéré [BEEG16] constructed stationary discrete Hammersley lines with product Bernoulli/Geometric invariant measures for vertex-weighted models. Our Section 5 adapts Model 1 of [BEEG16] into an anisotropic edge-covering flow on rectangular subgrids.
- *Low-density directed LPP:* Martin [Mar04] and Bodineau and Martin [BM05] established universal small-density asymptotics for directed LPP shape functions governed by mean and variance.

**Formal verification and code availability.** The complete proofs of Theorems 1.1–1.2 and Corollary 1.3 (Sections 1–5) have been formally verified in Lean 4.36.0 with Mathlib (zero `sorry`s and zero unapproved axioms); see Acknowledgments for full verification details, AI-assistance attribution, and the public repository link (`https://github.com/JianruiZhang/oriented-percolation-flows`).

---

## 2. Deterministic Foundations, Planar Duality, and Existence of $v(p)$

### 2.1 Degree Structure, Exact Complement Identity, and Boundary Restoration

For $n \ge 2$, the graph $G_n'$ has the following elementary structure:
1. **No edge enters $S_n$**, and **no edge leaves $T_n$**: any predecessor of a vertex in $S_n$ lies in $S_n$, and any successor of a vertex in $T_n$ lies in $T_n$, so all such edges are deleted.
2. **Interior degree balance:** every interior vertex $(x,y) \in \{1,\dots,n-2\}^2$ has in-degree $2$ and out-degree $2$ in $G_n'$.
3. **Acyclicity:** every edge increases $x+y$ by $1$, so $G_n'$ is a directed acyclic graph (DAG).
4. **Min-cut capacity $K = 2n-2$:** the edges leaving $S_n$ are $(0,y)\to(1,y)$ for $1\le y\le n-2$ ($n-2$ edges), $(x,0)\to(x,1)$ for $1\le x\le n-2$ ($n-2$ edges), and the two direct $S_n\to T_n$ corner edges $(0,n-2)\to(0,n-1)$ and $(n-2,0)\to(n-1,0)$, giving $K := |d^+(S_n)| = |d^-(T_n)| = 2n-2$. (Note that $|E(G_n')| = 2n(n-1) - (4n-6) = 2n^2 - 6n + 6$ for $n \ge 2$, and for $n \ge 3$ the corner $(0,0)$ is isolated in $G_n'$.)

**Lemma 2.1 (Exact Complement Identity and Boundary Restoration).**
1. *For every $n \ge 1$ and every open/closed colouring of $G_n'$,*

$$
V(n,p) + U(n,p) = 2n - 2.
\tag{2.1}
$$

2. *Let $\widetilde{V}_n$ denote the maximum number of edge-disjoint open oriented $S_n \to T_n$ paths in the full graph $G_n$ (with all deleted $S_n$–$S_n$ and $T_n$–$T_n$ edges restored). Then $\widetilde{V}_n = V(n,p)$ deterministically for every $n \ge 1$ and every colouring.*

*Proof.*
(1) For $n=1$ both sides of (2.1) are $0$. Assume $n \ge 2$. Because $G_n'$ is acyclic, the $\{0,1\}$ edge-indicator of any family of edge-disjoint $S_n \to T_n$ paths is an integral $\{0,1\}$-flow (satisfying conservation at every interior vertex) whose value $\operatorname{val}(f) := \sum_{e \in d^+(S_n)} f(e)$ equals the number of paths; conversely, any integral $\{0,1\}$-flow on a DAG decomposes into $\operatorname{val}(f)$ edge-disjoint $S_n \to T_n$ paths covering every edge with $f(e)=1$. Hence $U(n,p)$ equals the minimum value $U_{\mathrm{flow}}$ of an integral flow $f \in \{0,1\}^{E(G_n')}$ satisfying $f(e) = 1$ for all $e \in F$ (feasible because the all-ones flow $\mathbf{1}_{E(G_n')}$ is conservative and has value $K = 2n-2$).

Let $g \in \{0,1\}^{E(G_n')}$ be the indicator of some optimal family of $V(n,p)$ edge-disjoint open $S_n \to T_n$ paths, so $g(e) = 0$ on $F$ and $\operatorname{val}(g) = V(n,p)$. Set $f := \mathbf{1}_{E(G_n')} - g \in \{0,1\}^{E(G_n')}$. At every interior vertex $v$, in-degree $=$ out-degree $= 2$ gives

$$
\sum_{e\text{ into }v} f(e) = 2 - \sum_{e\text{ into }v} g(e) = 2 - \sum_{e\text{ out of }v} g(e) = \sum_{e\text{ out of }v} f(e),
$$

so $f$ is a valid $\{0,1\}$-flow with $f(e) = 1$ on $F$ and $\operatorname{val}(f) = K - V(n,p)$. Hence $U(n,p) \le K - V(n,p)$. Conversely, let $f$ be a minimum-value integral covering flow ($\operatorname{val}(f) = U(n,p)$, $f(e) = 1$ on $F$). Then $g := \mathbf{1}_{E(G_n')} - f$ is a valid $\{0,1\}$-flow supported on $O$ with $\operatorname{val}(g) = K - U(n,p)$, giving $V(n,p) \ge K - U(n,p)$. Combining both inequalities yields (2.1).

(2) Clearly $\widetilde{V}_n \ge V(n,p)$ since $G_n' \subseteq G_n$. Conversely, let $\mathcal{P}$ be any family of edge-disjoint open $S_n \to T_n$ paths in $G_n$. For each $P \in \mathcal{P}$, truncate $P$ at its first visit to $T_n$ (removing all $T_n$–$T_n$ suffix edges) and at its last visit to $S_n$ (removing all $S_n$–$S_n$ prefix edges; since edges move up/right, once $P$ leaves $S_n$ it never re-enters $S_n$). The truncated paths $P' \subseteq P$ are open, edge-disjoint, start in $S_n$, end in $T_n$, and lie entirely in $G_n'$. Thus $V(n,p) \ge \widetilde{V}_n$. $\square$

### 2.2 Min-Flow/Max-Cut Duality and Island/Hole Domination

For $n \ge 2$, call a vertex subset $A \subseteq V_n$ **admissible** if $S_n \subseteq A \subseteq V_n \setminus T_n$. For any $X \subseteq V_n$, let $d^+(X)$ and $d^-(X)$ denote the sets of directed edges of the full graph $G_n$ leaving $X$ and entering $X$, respectively. Note that for any admissible $A$, no $S_n$–$S_n$ or $T_n$–$T_n$ edge can cross between $A$ and $V_n \setminus A$, so $d^\pm(A) \subseteq E(G_n')$. Define

$$
\operatorname{score}_F(X) := |d^+(X) \cap F| - |d^-(X)|.
\tag{2.2}
$$

**Lemma 2.2 (Min-Flow/Max-Cut and Island/Hole Domination).** *Fix $n \ge 2$ and $F \subseteq E(G_n')$.*
1. *For every admissible $A$, $|d^+(A)| - |d^-(A)| = 2n - 2$, and*

$$
U(n,p) = \max_{A \text{ admissible}} \operatorname{score}_F(A) = \max_{S_n \subseteq A \subseteq V_n \setminus T_n} \bigl[\,|d^+(A) \cap F| - |d^-(A)|\,\bigr].
\tag{2.3}
$$

2. *The maximum in (2.3) is attained by an admissible set $A^*$ such that both $A^*$ and $V_n \setminus A^*$ are connected in the undirected $4$-neighbour graph of $G_n$.*

*Proof.*
(1) Summing the flow conservation of $\mathbf{1}_{E(G_n')}$ over all vertices in $A$ (each interior vertex in $A \setminus S_n$ has $\mathrm{out} - \mathrm{in} = 0$, while $S_n$ has total outflow $K = 2n-2$ and inflow $0$) yields $|d^+(A)| - |d^-(A)| = K = 2n-2$. By the max-flow/min-cut theorem with unit capacities on $O$ and zero capacities on $F$, $V(n,p) = \min_{A\text{ admissible}} |d^+(A) \cap O|$. By Lemma 2.1(1) and $|d^+(A)| = |d^+(A)\cap O| + |d^+(A)\cap F|$,

$$
U(n,p) = K - V(n,p) = \max_{A\text{ admissible}} \bigl(K - |d^+(A)\cap O|\bigr) = \max_{A\text{ admissible}} \bigl[|d^+(A)\cap F| - (|d^+(A)| - K)\bigr],
$$

which equals (2.3) since $|d^+(A)| - K = |d^-(A)|$.

(2) Let $A$ be admissible. If $C \subseteq A \setminus S_n$ is a $4$-connected component (an **island**) of $A$ disjoint from $S_n$, then $B := A \setminus C$ is admissible, no edge joins $B$ and $C$, so $d^\pm(A) = d^\pm(B) \,\dot{\cup}\, d^\pm(C)$. Since $C \cap (S_n \cup T_n) = \varnothing$, $C$ consists solely of interior vertices of $G_n$ (each of in-degree $=$ out-degree $= 2$), whence $|d^+(C)| = |d^-(C)|$. Thus

$$
\operatorname{score}_F(B) - \operatorname{score}_F(A) = |d^-(C)| - |d^+(C)\cap F| \ge |d^-(C)| - |d^+(C)| = 0.
$$

Symmetrically, if $H \subseteq (V_n \setminus A) \setminus T_n$ is a $4$-connected component (a **hole**) of $V_n \setminus A$ disjoint from $T_n$, then $B := A \cup H$ is admissible, $H$ consists solely of interior vertices (so $|d^+(H)| = |d^-(H)|$), and $d^+(A) = d^+(B) \,\dot{\cup}\, d^-(H)$, $d^-(A) = d^-(B) \,\dot{\cup}\, d^+(H)$, whence

$$
\operatorname{score}_F(B) - \operatorname{score}_F(A) = |d^+(H)| - |d^-(H)\cap F| \ge |d^+(H)| - |d^-(H)| = 0.
$$

Each island removal strictly decreases the total cut perimeter $|d^+(A)| + |d^-(A)|$ by $|d^+(C)| + |d^-(C)| \ge 2$ (as any nonempty finite interior set $C$ has $|d^+(C)| = |d^-(C)| \ge 1$), and symmetrically each hole filling strictly decreases $|d^+(A)| + |d^-(A)|$ by $|d^+(H)| + |d^-(H)| \ge 2$. Hence the iteration cannot cycle and terminates in finitely many steps at an admissible $A^*$ with $\operatorname{score}_F(A^*) \ge \operatorname{score}_F(A)$ such that every component of $A^*$ intersects $S_n$ and every component of $V_n \setminus A^*$ intersects $T_n$. Since $S_n$ and $T_n$ are each $4$-connected in $G_n$, both $A^*$ and $V_n \setminus A^*$ are $4$-connected. $\square$

### 2.3 Planar Dual Walk Representations and Monotone Lower Bound

Embed $G_n$ in $\mathbb{R}^2$ with primal vertices at $(x,y) \in \{0,\dots,n-1\}^2$. Define the **dual lattice** $D_n$ on vertex set $\{0,\dots,n-1\}^2$, where dual vertex $(i,j)$ is located at the cell center $(i - \tfrac{1}{2}, j - \tfrac{1}{2})$ of the unit square $[i-1,i]\times[j-1,j]$ whose upper-right primal corner is $(i,j)$. (The $2n-1$ cells along $i=0$ or $j=0$ are ghost cells just outside $[0,n-1]^2$.) Each unit dual step crosses exactly one primal edge as follows:

| Dual step | Crossed primal edge | Orientation |
| :--- | :--- | :--- |
| Right: $(i,j) \to (i+1,j)$ | Vertical: $(i,j-1) \to (i,j)$ | Forward |
| Down: $(i,j) \to (i,j-1)$ | Horizontal: $(i-1,j-1) \to (i,j-1)$ | Forward |
| Left: $(i,j) \to (i-1,j)$ | Vertical: $(i-1,j-1) \to (i-1,j)$ | Backward |
| Up: $(i,j) \to (i,j+1)$ | Horizontal: $(i-1,j) \to (i,j)$ | Backward |

Let $D_n'$ be the subgraph of $D_n$ containing those dual steps whose crossed primal edge lies in $E(G_n')$, and let $\mathcal{W}_n'$ be the set of all finite walks in $D_n'$ from $\mathrm{TL}_n := (0,n-1)$ to $\mathrm{BR}_n := (n-1,0)$. For $W \in \mathcal{W}_n'$, let $X_{\mathrm{fwd}}(W)$ and $O_{\mathrm{fwd}}(W)$ denote the numbers of forward steps of $W$ crossing edges in $F$ and $O$, respectively, let $b(W)$ denote the number of backward steps of $W$, and define

$$
\operatorname{score}(W) := X_{\mathrm{fwd}}(W) - b(W).
\tag{2.4}
$$

Define the anti-diagonal coordinate $\tau(i,j) := i - j$ on dual vertices. Every forward step increments $\tau$ by $+1$, and every backward step decrements $\tau$ by $-1$. Since $\tau(\mathrm{TL}_n) = -(n-1)$ and $\tau(\mathrm{BR}_n) = n-1$, every walk $W \in \mathcal{W}_n'$ satisfies

$$
|\mathrm{fwd}(W)| - b(W) = 2n - 2, \qquad |W| = 2n - 2 + 2b(W).
\tag{2.5}
$$

A walk $W \in \mathcal{W}_n'$ is **monotone** if $b(W) = 0$ (right and down steps only); every monotone walk takes exactly $n-1$ right and $n-1$ down steps, crossing $2n-2$ distinct primal edges. Define the **monotone Bernoulli edge LPP** variable

$$
M(n,q) := \max_{\substack{W \in \mathcal{W}_n' \\ W \text{ monotone}}} X_{\mathrm{fwd}}(W) \qquad (n \ge 2), \qquad M(1,q) := 0.
\tag{2.6}
$$

**Proposition 2.3 (Planar Dual Walk Representations and Monotone Lower Bound).** *For every $n \ge 2$ and every colouring of $G_n'$:*
1. *(Dual representation of $U$):*

$$
U(n,p) = \max_{W \in \mathcal{W}_n'} \operatorname{score}(W) = \max_{\substack{W \in \mathcal{W}_n' \\ W \text{ simple}}} \bigl[\,X_{\mathrm{fwd}}(W) - b(W)\,\bigr].
\tag{2.7}
$$

2. *(Dual representation of $V$):*

$$
V(n,p) = \min_{W \in \mathcal{W}_n'} O_{\mathrm{fwd}}(W).
\tag{2.8}
$$

3. *(Monotone lower bound):* *An admissible set $A$ is a lower set (i.e., $(x,y)\in A \Rightarrow (x',y')\in A$ for all $0\le x'\le x$, $0\le y'\le y$) if and only if $d^-(A) = \varnothing$, if and only if $|d^+(A)| = 2n-2$; such sets are in bijection with monotone walks in $\mathcal{W}_n'$ (of cardinality $\binom{2n-4}{n-2}$). Consequently, deterministically,*

$$
U(n,p) \ge M(n,q).
\tag{2.9}
$$

*Proof.*
(1) Let $A$ be an admissible set with both $A$ and $V_n \setminus A$ $4$-connected. Colour vertices in $A$ black and vertices in $V_n \setminus A$ white. Because both regions are $4$-connected and $S_n \subseteq A$, $T_n \subseteq V_n \setminus A$, the dual boundary $\partial A = d^+(A) \cup d^-(A)$ contains no detached closed loops and no diagonal pinch vertices (a vertex with two diagonally opposite black and two diagonally opposite white corners would disconnect one of the two $4$-connected regions). Hence $\partial A$ traces a single simple dual walk $W_A \in \mathcal{W}_n'$ from $\mathrm{TL}_n$ to $\mathrm{BR}_n$ keeping black on its right. By the crossing table above, forward steps of $W_A$ cross precisely $d^+(A)$ and backward steps cross precisely $d^-(A)$, so $\operatorname{score}(W_A) = \operatorname{score}_F(A)$. By Lemma 2.2(2), this gives $\max_{W \text{ simple}} \operatorname{score}(W) \ge U(n,p)$.

Conversely, let $W \in \mathcal{W}_n'$ be any walk. If $W$ self-intersects, it contains a closed dual loop $C$. Because $C$ has zero net $\tau$-displacement, it has equal numbers of forward and backward steps; if $C$ crosses $c$ closed edges forward, $o$ open edges forward, and $c+o$ edges backward, its score is $c - (c+o) = -o \le 0$. Deleting $C$ does not decrease $\operatorname{score}(W)$, so $\max_{W \in \mathcal{W}_n'} \operatorname{score}(W)$ is attained on a simple walk $W^*$. A simple $\mathrm{TL}_n \to \mathrm{BR}_n$ walk separates $V_n$ into a lower-left region $A$ (containing $S_n$) and an upper-right region $V_n \setminus A$ (containing $T_n$) with $\partial A$ equal to the edges crossed by $W^*$ and matching forward/backward classification, so $\operatorname{score}(W^*) = \operatorname{score}_F(A) \le U(n,p)$. This proves (2.7).

(2) By Lemma 2.1(1) and (2.5), for every $W \in \mathcal{W}_n'$,

$$
(2n-2) - \operatorname{score}(W) = \bigl(|\mathrm{fwd}(W)| - b(W)\bigr) - \bigl(X_{\mathrm{fwd}}(W) - b(W)\bigr) = O_{\mathrm{fwd}}(W).
$$

Minimizing over $W \in \mathcal{W}_n'$ and applying (2.7) yields (2.8). (Note in particular that backward dual steps carry weight $0$ in the dual shortest-path problem for $V(n,p)$.)

(3) By Lemma 2.2(1), $|d^+(A)| = 2n-2 \iff d^-(A) = \varnothing$. The condition $d^-(A) = \varnothing$ means $A$ is closed under predecessors, i.e., $A$ is a lower set; its boundary walk $W_A$ has $b(W_A) = 0$ (monotone). Restricting the maximum in (2.3) or (2.7) to monotone walks gives (2.9). $\square$

**Remark 2.1 (Strictness of $U \ge M$).** *The inequality (2.9) is strict with positive probability for all $n \ge 4$. On $G_4'$, taking $O = \{(1,2)\to(1,3),\; (2,0)\to(2,1),\; (2,1)\to(2,2)\}$ and all other $11$ edges closed yields $U(4,p) = 6$ (attained by a non-monotone cut with $8$ forward closed edges and $2$ backward edges) whereas every monotone walk crosses at most $M(4,q) = 5$ closed edges. Exhaustively, $U > M$ holds on $480/16{,}384 \approx 2.93\%$ of colourings of $G_4'$.*

### 2.4 Existence of the Throughput Limit $v(p)$

The dual walk representation (2.8) yields an immediate, self-contained proof that $v(p)$ exists.

**Proposition 2.4 (Existence of $v(p)$).** *For every $p \in [0,1]$, the sequence $f(m) := \mathbb{E}[V(m+1, p)]$ ($m \ge 1$) is subadditive: $f(m_1 + m_2) \le f(m_1) + f(m_2)$ for all $m_1, m_2 \ge 1$. Consequently, the limit*

$$
v(p) := \lim_{n \to \infty} \frac{\mathbb{E}[V(n,p)]}{2n} = \frac{1}{2} \inf_{m \ge 1} \frac{\mathbb{E}[V(m+1,p)]}{m} \in [0, 1]
$$

*exists, and $1 - v(1-q) = \lim_{n \to \infty} \mathbb{E}[U(n, 1-q)]/(2n)$.*

*Proof.* Fix integers $m_1, m_2 \ge 1$ and set $n := m_1 + m_2 + 1$. Consider the two translations $\Psi_1(i,j) := (i, j + m_2)$ on $\{0,\dots,m_1\}^2$ and $\Psi_2(i,j) := (i + m_1, j)$ on $\{0,\dots,m_2\}^2$, which map $\mathrm{TL}_{m_1+1} \mapsto \mathrm{TL}_n$, $\mathrm{BR}_{m_1+1} \mapsto z := (m_1, m_2)$, $\mathrm{TL}_{m_2+1} \mapsto z$, and $\mathrm{BR}_{m_2+1} \mapsto \mathrm{BR}_n$.

We verify that every edge $e \in E(G_{m_r+1}')$ translates into an edge $\Psi_r(e) \in E(G_n')$ ($r=1,2$) via the preimage inclusions $\Psi_r^{-1}(S_n) \subseteq S_{m_r+1}$ and $\Psi_r^{-1}(T_n) \subseteq T_{m_r+1}$:
- For $r=1$: if $(X,Y) = (x, y+m_2) \in S_n$ with $0 \le x,y \le m_1$, then $Y \ge m_2 \ge 1$ forces $X = x = 0$ and $Y \le n-2 = m_1+m_2-1$, hence $y \le m_1 - 1$, so $(x,y) \in S_{m_1+1}$. If $(X,Y) \in T_n$, then $X \le m_1 < n-1$ forces $Y = n-1$, hence $y = m_1$, so $(x,y) \in T_{m_1+1}$.
- For $r=2$: symmetrically, $(X,Y) = (x+m_1, y) \in S_n$ forces $y = 0$ and $x \le m_2 - 1$, so $(x,y) \in S_{m_2+1}$; $(X,Y) \in T_n$ forces $X = n-1$, so $x = m_2$ and $(x,y) \in T_{m_2+1}$.

Thus $\Psi_r(e)$ cannot have both endpoints in $S_n$ or both in $T_n$, so $\Psi_r(E(G_{m_r+1}')) \subseteq E(G_n')$ and $\Psi_r(D_{m_r+1}') \subseteq D_n'$. Concatenating a minimizing dual walk $W_1$ for $O_{\mathrm{fwd}}$ in $\Psi_1(D_{m_1+1}')$ with a minimizing dual walk $W_2$ in $\Psi_2(D_{m_2+1}')$ yields a valid walk $W_1 \circ W_2 \in \mathcal{W}_n'$. By (2.8),

$$
V(m_1 + m_2 + 1, p) \le O_{\mathrm{fwd}}(W_1 \circ W_2) = V_1(m_1 + 1, p) + V_2(m_2 + 1, p),
$$

where $V_r(m_r+1, p) \stackrel{d}{=} V(m_r+1, p)$. Taking expectations gives $f(m_1+m_2) \le f(m_1) + f(m_2)$. Since $0 \le f(m) \le 2m$, Fekete's subadditive lemma implies that $\lim_{m\to\infty} f(m)/m = \inf_{m\ge 1} f(m)/m \in [0,2]$ exists. Dividing by $2$ and applying Lemma 2.1(1) completes the proof. $\square$

---

## 3. The Lower Bound

In this section we establish the matching lower bound

$$
\liminf_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} \ge \liminf_{q \downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \ge 1.
\tag{3.1}
$$

### 3.1 Height Parametrization and Anti-Diagonal Superadditivity of $M(n,q)$

For $n \ge 2$, any admissible lower set $A \subseteq V_n$ is uniquely parametrized by its **column heights** $h_x := \max\{y : (x,y) \in A\}$ ($0 \le x \le n-1$, with $\max \varnothing := -1$), which form a non-increasing integer sequence satisfying

$$
n - 2 = h_0 \ge h_1 \ge \cdots \ge h_{n-2} \ge 0, \qquad h_{n-1} = -1.
\tag{3.2}
$$

The out-cut $d^+(A_h)$ of the lower set $A_h = \{(x,y) : 0 \le y \le h_x\}$ partitions disjointly into $n-1$ vertical edges and $n-1$ horizontal edges:

$$
d^+(A_h) = \bigl\{(x, h_x) \to (x, h_x+1) : 0 \le x \le n-2\bigr\}
\;\dot{\cup}\;
\bigl\{(x, y) \to (x+1, y) : 0 \le x \le n-2,\; h_{x+1} < y \le h_x\bigr\}.
\tag{3.3}
$$

Every edge in (3.3) survives in $G_n'$: an up-edge $(x,h_x)\to(x,h_x+1)$ has $x \le n-2$ (so it cannot be $T_n$–$T_n$) and at $x=0$ has $h_0 = n-2$ (so its head $(0,n-1) \in T_n$, not $S_n$); a right-edge $(x,y)\to(x+1,y)$ has $y \le h_x \le n-2$ (so it cannot be $T_n$–$T_n$), and if both endpoints lay in $S_n$ then $y=0$ would be forced (at $x=0$, $(1,y)\in S_n \Rightarrow y=0$; at $x\ge 1$, $(x,y)\in S_n \Rightarrow y=0$), whence $h_{x+1} < 0$ forces $x+1 = n-1$ by (3.2), giving $(n-2,0)\to(n-1,0)$ whose head $(n-1,0) \notin S_n$, a contradiction. By Proposition 2.3(3), $M(n,q) = \max_{h \text{ as in }(3.2)} |d^+(A_h) \cap F|$.

**Lemma 3.1 (General Anti-Diagonal Superadditivity of $M$).** *For all integers $n_1, n_2 \ge 1$ and all $q \in [0,1]$,*

$$
\mathbb{E}[M(n_1 + n_2, q)] \ge \mathbb{E}[M(n_1, q)] + \mathbb{E}[M(n_2, q)] + 2q.
\tag{3.4}
$$

*Consequently, $\mu_{\mathrm{LPP}}(q) := \lim_{n\to\infty} \mathbb{E}[M(n,q)]/n = \sup_{n\ge 1} \mathbb{E}[M(n,q)]/n$ exists for every $q \in [0,1]$, and for every fixed integer $L \ge 1$,*

$$
1 - v(1-q) \ge \frac{\mu_{\mathrm{LPP}}(q)}{2} \ge \frac{\mathbb{E}[M(L,q)]}{2L}.
\tag{3.5}
$$

*Proof.* Set $n := n_1 + n_2$. Consider first $n_1, n_2 \ge 2$. Embed $V_{n_1}$ and $V_{n_2}$ into the two disjoint anti-diagonal rectangles $R_1 := [0,n_1-1]\times[n_2, n-1]$ and $R_2 := [n_1, n-1]\times[0, n_2-1]$ via the translations $\Phi_1(x,y) := (x, y+n_2)$ and $\Phi_2(x,y) := (x+n_1, y)$. By the same preimage check as in Proposition 2.4, $\Phi_r^{-1}(S_n) \subseteq S_{n_r}$ and $\Phi_r^{-1}(T_n) \subseteq T_{n_r}$ ($r=1,2$), so $\Phi_r(E(G_{n_r}')) \subseteq E(G_n')$. Since $R_1 \cap R_2 = \varnothing$, the restricted edge colourings on $\Phi_1(E(G_{n_1}'))$ and $\Phi_2(E(G_{n_2}'))$ are independent copies of the colourings of $G_{n_1}'$ and $G_{n_2}'$.

Let $h^{(1)}$ and $h^{(2)}$ be height sequences attaining $M_1 := M(n_1,q)$ on $\Phi_1(G_{n_1}')$ and $M_2 := M(n_2,q)$ on $\Phi_2(G_{n_2}')$, and stitch them into

$$
H_x := \begin{cases}
h^{(1)}_x + n_2, & 0 \le x \le n_1 - 1, \\
h^{(2)}_{x - n_1}, & n_1 \le x \le n - 1.
\end{cases}
$$

Then $H_0 = (n_1-2)+n_2 = n-2$, $H_{n-1} = h^{(2)}_{n_2-1} = -1$, and at the interface $H_{n_1-1} = -1 + n_2 = n_2 - 1 > n_2 - 2 = h^{(2)}_0 = H_{n_1} \ge 0$, so $H$ satisfies (3.2). Applying (3.3) to $H$ yields the disjoint union

$$
d^+(A_H) = \Phi_1\bigl(d^+(A_{h^{(1)}})\bigr) \;\dot{\cup}\; \Phi_2\bigl(d^+(A_{h^{(2)}})\bigr) \;\dot{\cup}\; E^{\mathrm{extra}},
$$

where $E^{\mathrm{extra}} := \{(n_1-1, n_2-1)\to(n_1-1, n_2),\; (n_1-1, n_2-1)\to(n_1, n_2-1)\}$. Disjointness follows directly from column indices: block $1$'s cut edges originate at columns $x \le n_1 - 2$, block $2$'s cut edges originate at columns $x \ge n_1$, and both edges of $E^{\mathrm{extra}}$ originate at column $x = n_1 - 1$. Both edges of $E^{\mathrm{extra}}$ have interior tail $(n_1-1, n_2-1) \in \{1,\dots,n-2\}^2$ and survive in $G_n'$. Hence, pathwise,

$$
M(n_1+n_2, q) \ge |d^+(A_H)\cap F| = M_1 + M_2 + |E^{\mathrm{extra}}\cap F|.
$$

Taking expectations yields (3.4) for $n_1, n_2 \ge 2$.

For the boundary cases: if $n_1 = n_2 = 1$, $M(1,q) = 0$ and $\mathbb{E}[M(2,q)] = 2q$, so (3.4) holds with equality. If $n_1 = 1$ and $n_2 \ge 2$, define $H_0 := n_2 - 1$ and $H_{x+1} := h^{(2)}_x$ ($0 \le x \le n_2-1$) on $G_{n_2+1}'$; then $H_0 - H_1 = 1$ gives two extra edges $(0, n_2-1)\to(0, n_2)$ and $(0, n_2-1)\to(1, n_2-1)$ at column $0$ (both surviving in $G_{n_2+1}'$ and disjoint from the shifted cut in columns $x \ge 1$), giving $\mathbb{E}[M(n_2+1,q)] \ge \mathbb{E}[M(n_2,q)] + 2q$. The case $n_2 = 1, n_1 \ge 2$ is symmetric.

By Fekete's superadditive lemma (as $0 \le \mathbb{E}[M(n,q)] \le 2n-2$), $\mu_{\mathrm{LPP}}(q) = \lim_{n\to\infty}\mathbb{E}[M(n,q)]/n = \sup_{n\ge 1}\mathbb{E}[M(n,q)]/n$ exists. Combining Proposition 2.3(3) ($U \ge M$), Proposition 2.4, and $\mu_{\mathrm{LPP}}(q) \ge \mathbb{E}[M(L,q)]/L$ yields (3.5). $\square$

### 3.2 Good-Site Reduction and Pathwise Domination

Fix $n \ge 3$. For each interior site $(i,j) \in \{1,\dots,n-2\}^2$, both outgoing edges $(i,j)\to(i,j+1)$ and $(i,j)\to(i+1,j)$ survive in $G_n'$. Define the **good-site indicator**

$$
Z_{i,j} := \mathbf{1}\bigl\{(i,j)\to(i,j+1) \in F\bigr\} \;\vee\; \mathbf{1}\bigl\{(i,j)\to(i+1,j) \in F\bigr\} \in \{0,1\}.
\tag{3.6}
$$

Because these edge pairs are pairwise disjoint across $(i,j) \in \{1,\dots,n-2\}^2$, the variables $\{Z_{i,j}\}$ are i.i.d. $\mathrm{Bern}(\gamma)$ with

$$
\gamma := 1 - (1 - q)^2 = 2q - q^2.
\tag{3.7}
$$

Let $\Lambda_n$ denote the length of the longest strictly decreasing chain of good sites:

$$
\Lambda_n := \max\bigl\{k \ge 0 : \exists\, (i_1,j_1),\dots,(i_k,j_k) \in \{1,\dots,n-2\}^2 \text{ with } Z_{i_r,j_r}=1,\; i_1 < \dots < i_k,\; j_1 > \dots > j_k\bigr\}.
\tag{3.8}
$$

**Lemma 3.2 (Good-Site Domination).** *For every $n \ge 3$ and every colouring of $G_n'$,*

$$
M(n,q) \ge \Lambda_n.
\tag{3.9}
$$

*Proof.* Let $(i_1,j_1),\dots,(i_k,j_k)$ be a strictly decreasing chain of good sites attaining $\Lambda_n = k$ (if $k=0$, (3.9) is trivial). Begin with the staircase height sequence

$$
h_x := \begin{cases}
n - 2, & x = 0, \\
j_1, & 1 \le x \le i_1 - 1, \\
j_r, & i_r \le x \le i_{r+1} - 1 \quad (1 \le r \le k-1), \\
j_k, & i_k \le x \le n - 2, \\
-1, & x = n - 1.
\end{cases}
$$

Since $1 \le j_k < \dots < j_1 \le n-2$, $h$ satisfies (3.2) and its cut $d^+(A_h)$ contains the up-edge $(i_r, j_r)\to(i_r, j_r+1)$ for every $r \in \{1,\dots,k\}$.

For each $r \in \{1,\dots,k\}$ whose up-edge $(i_r, j_r)\to(i_r, j_r+1)$ is **open**, its right-edge $(i_r, j_r)\to(i_r+1, j_r)$ is closed (as $Z_{i_r,j_r}=1$), and lies in $d^+(A_h)$ if and only if $h_{i_r+1} < j_r$. We enforce this without disturbing any other chain site:
- If $r < k$ and $i_{r+1} \ge i_r + 2$, replace the constant plateau $h_{i_r+1} = \dots = h_{i_{r+1}-1} = j_r$ by $j_r - 1$. Since $j_r > j_{r+1}$, we have $j_r - 1 \ge j_{r+1} \ge 1$, preserving (3.2) and ensuring $h_{i_r+1} = j_r - 1 < j_r = h_{i_r}$. (If $i_{r+1} = i_r + 1$, then $h_{i_r+1} = j_{r+1} < j_r$ already holds.)
- If $r = k$ and $i_k < n - 2$, replace the tail $h_{i_k+1} = \dots = h_{n-2} = j_k$ by $j_k - 1 \ge 0$, ensuring $h_{i_k+1} = j_k - 1 < j_k$. (If $i_k = n - 2$, then $h_{n-1} = -1 < j_k$ already holds.)

These modifications act on pairwise disjoint column blocks strictly between chain indices $i_r$, never alter $h_{i_r} = j_r$, and preserve (3.2). After all modifications, each chain site $(i_r, j_r)$ contributes a closed outgoing edge (distinct across $r$) to $d^+(A_h)$, proving $M(n,q) \ge |d^+(A_h)\cap F| \ge k = \Lambda_n$. $\square$

### 3.3 Poissonization Coupling and Proof of the Lower Bound

Fix $m > 0$, set $\eta := \sqrt{2q}$, and set $n = L(q) := \lfloor m/\eta \rfloor$ (with $q$ small enough that $n \ge 3$). Let $\Pi$ be a unit-rate Poisson point process on $[0,m]^2$, and let $L_{\mathrm{Pois}}(m)$ denote the length of the longest strictly decreasing chain in $\Pi$ (i.e., $x_1 < \dots < x_k$ and $y_1 > \dots > y_k$). Note that for any finite point set $P$, adding, deleting, or moving a single point changes the longest decreasing chain length $L(P)$ by at most $1$.

**Proposition 3.3 (Scaling Limit and Proof of (3.1)).** *For every fixed $m > 0$,*

$$
\lim_{q \downarrow 0} \mathbb{E}[\Lambda_{L(q)}] = \mathbb{E}[L_{\mathrm{Pois}}(m)].
\tag{3.10}
$$

*Consequently,*

$$
\liminf_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} \ge \liminf_{q \downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \ge 1.
\tag{3.11}
$$

*Proof.* Partition $[0,m]^2$ into $n^2$ half-open squares $Q_{i,j} := [i\eta', (i+1)\eta')\times[j\eta', (j+1)\eta')$ ($0 \le i,j \le n-1$) of side $\eta' := m/n = \eta + O(\eta^2)$, so $\lambda_q := (\eta')^2 = 2q + O(q^{3/2})$. We transport $\mathbb{E}[L(\Pi)]$ to $\mathbb{E}[\Lambda_n]$ via three explicit Lipschitz couplings:

- **Step 1 (Poisson points to cell representatives).** For each interior cell $Q_{i,j}$ ($1 \le i,j \le n-2$), if $\Pi(Q_{i,j}) \ge 1$, pick one point of $\Pi \cap Q_{i,j}$ uniformly at random as its representative; discard all remaining points in $Q_{i,j}$ and all points in the $4n-4$ border cells ($i\in\{0,n-1\}$ or $j\in\{0,n-1\}$). Let $\Pi^{(2)}$ be the set of retained representatives. For each interior cell, $\Pi(Q_{i,j}) \sim \mathrm{Poisson}(\lambda_q)$ has $\mathbb{E}[(\Pi(Q_{i,j})-1)_+] = \lambda_q - (1 - e^{-\lambda_q}) \le \lambda_q^2/2$, while the $4n-4$ border cells have expected total count $(4n-4)\lambda_q = O(m\sqrt{q})$. Summing over all cells, the expected total number of deleted points satisfies

$$
\mathbb{E}[\#\mathrm{deleted}] \le (n-2)^2 \frac{\lambda_q^2}{2} + (4n-4)\lambda_q = O(m^2 q) + O(m\sqrt{q}) \to 0.
$$

Since deleting one point changes $L$ by at most $1$, $|\mathbb{E}[L(\Pi^{(2)})] - \mathbb{E}[L(\Pi)]| \le \mathbb{E}[\#\mathrm{deleted}] = O_m(\sqrt{q})$.

- **Step 2 (Continuum representative chain vs. lattice chain).** Let $\Pi_q^{\mathrm{cpl}} := \{(i,j) \in \{1,\dots,n-2\}^2 : \Pi(Q_{i,j}) \ge 1\}$ be the set of occupied interior lattice sites, which are i.i.d. $\mathrm{Bern}(p_{\mathrm{cpl}})$ with $p_{\mathrm{cpl}} := 1 - e^{-\lambda_q} = 2q + O(q^{3/2})$.
  - *Lower bound on $L(\Pi_q^{\mathrm{cpl}})$:* Let $r_1,\dots,r_k$ be a longest strictly decreasing chain in $\Pi^{(2)}$, with $r_t \in Q_{i_t,j_t}$. Then $i_1 \le \dots \le i_k$ and $j_1 \ge \dots \ge j_k$. Define the set of consecutive tie indices $D := \{t \in \{2,\dots,k\} : i_{t-1} = i_t \text{ or } j_{t-1} = j_t\}$. Removing all $t \in D$ leaves a strictly decreasing lattice chain: if $t < t'$ are consecutive survivors and $i_t = i_{t'}$, then monotonicity forces $i_t = i_{t+1} = \dots = i_{t'-1} = i_{t'}$, whence $t' \in D$, a contradiction; identically $j_t > j_{t'}$. Moreover, $|D|$ is at most the total number of same-column and same-row pairs in $\Pi_q^{\mathrm{cpl}}$. In each column, the number of occupied interior sites is $\mathrm{Bin}(n-2, p_{\mathrm{cpl}})$, so using $p_{\mathrm{cpl}} \le \lambda_q$,

$$
\mathbb{E}[|D|] \le 2(n-2)\binom{n-2}{2} p_{\mathrm{cpl}}^2 \le n^3 \lambda_q^2 = \frac{m^3}{(\eta')^3}(\eta')^4 = m^3 \eta' = O(m^3\sqrt{q}).
$$

  Hence $\mathbb{E}[L(\Pi_q^{\mathrm{cpl}})] \ge \mathbb{E}[L(\Pi^{(2)})] - O(m^3\sqrt{q})$.
  - *Upper bound on $L(\Pi_q^{\mathrm{cpl}})$:* Conversely, for any strictly decreasing lattice chain $(i_1,j_1),\dots,(i_k,j_k)$ in $\Pi_q^{\mathrm{cpl}}$, the corresponding representatives $r_t \in Q_{i_t,j_t}$ satisfy $x(r_s) < (i_s+1)\eta' \le i_t\eta' \le x(r_t)$ and $y(r_s) \ge j_s\eta' \ge (j_t+1)\eta' > y(r_t)$ for $s < t$, so $L(\Pi_q^{\mathrm{cpl}}) \le L(\Pi^{(2)})$ deterministically.

- **Step 3 (Per-site coupling to true good sites).** Maximally couple each $Z_{i,j} \sim \mathrm{Bern}(\gamma)$ ($\gamma = 2q-q^2$) independently to $\mathbf{1}\{\Pi(Q_{i,j}) \ge 1\} \sim \mathrm{Bern}(p_{\mathrm{cpl}})$. Since $|p_{\mathrm{cpl}} - \gamma| = O(q^{3/2})$, the expected number of differing interior sites is $(n-2)^2 |p_{\mathrm{cpl}} - \gamma| = O(m^2 \sqrt{q})$. Because flipping one site changes the longest decreasing chain by at most $1$, $|\mathbb{E}[\Lambda_n] - \mathbb{E}[L(\Pi_q^{\mathrm{cpl}})]| \le O(m^2\sqrt{q})$.

Combining Steps 1–3 gives $|\mathbb{E}[\Lambda_{L(q)}] - \mathbb{E}[L_{\mathrm{Pois}}(m)]| \to 0$ as $q \downarrow 0$ for each fixed $m > 0$, proving (3.10).

Finally, substituting $L = L(q)$ into the pointwise inequality (3.5) of Lemma 3.1 (which involves no interchange of limits) and applying Lemma 3.2 yields

$$
\frac{1 - v(1-q)}{\sqrt{2q}} \ge \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \ge \frac{\mathbb{E}[M(L(q), q)]}{2 L(q)\sqrt{2q}} \ge \frac{\mathbb{E}[\Lambda_{L(q)}]}{2 L(q)\sqrt{2q}}.
$$

Taking $\liminf_{q\downarrow 0}$ and using $L(q)\sqrt{2q} \to m$ and (3.10) gives

$$
\liminf_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} \ge \liminf_{q \downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \ge \frac{\mathbb{E}[L_{\mathrm{Pois}}(m)]}{2m}.
$$

Letting $m \to \infty$ and invoking the Vershik–Kerov / Aldous–Diaconis limit $\lim_{m\to\infty} \mathbb{E}[L_{\mathrm{Pois}}(m)]/m = 2$ [VK77, AD95] yields (3.11). $\square$

---

## 4. Upper Bound: Coarse-Grained Peierls and Slab Decomposition

Throughout Sections 4–5 and Appendix A, we extend the i.i.d. $\mathrm{Bern}(q)$ closed-edge set $F$ from $E(G_n')$ to all directed upward and rightward edges of $\mathbb{Z}^2$.

### 4.1 Rectangular Subgrids and Exact Dual Potential

For any integer rectangle of dual vertices $\widehat R = \{i_0, \dots, i_0 + w\} \times \{j_0, \dots, j_0 + h\}$ with integer width $w \ge 1$ and height $h \ge 1$, let $G(\widehat R)$ denote the dual primal subgrid whose edges are precisely the primal edges crossed by unit dual steps between adjacent vertices of $\widehat R$. In shifted primal coordinates, $G(\widehat R)$ has:
- interior vertices $\{1,\dots,w\} \times \{1,\dots,h\}$ (each with in-degree $=$ out-degree $= 2$);
- source boundary $S(\widehat R) := \{(0,y) : 1\le y\le h\} \cup \{(x,0) : 1\le x\le w\}$ (each vertex of out-degree $1$, in-degree $0$);
- sink boundary $T(\widehat R) := \{(w+1,y) : 1\le y\le h\} \cup \{(x,h+1) : 1\le x\le w\}$ (each vertex of in-degree $1$, out-degree $0$);
- $w(h+1)$ vertical edges $(x,y)\to(x,y+1)$ ($1\le x\le w$, $0\le y\le h$) and $(w+1)h$ horizontal edges $(x,y)\to(x+1,y)$ ($0\le x\le w$, $1\le y\le h$), for a total of $|E(G(\widehat R))| = 2wh + w + h$ edges.

Let $U(\widehat R)$ denote the minimum value of a conservative $\{0,1\}$-flow on $G(\widehat R)$ from $S(\widehat R)$ to $T(\widehat R)$ covering $F \cap E(G(\widehat R))$, and let $M(\widehat R)$ denote the maximum number of closed edges crossed by a monotone down-right dual walk in $\widehat R$ from $\mathrm{TL}(\widehat R) := (i_0, j_0+h)$ to $\mathrm{BR}(\widehat R) := (i_0+w, j_0)$. Deterministically, $U(\widehat R) \le |F \cap E(G(\widehat R))|$.

**Lemma 4.1 (Bounding Rectangle, Edge-Disjointness, and Exact Dual Potential).** *Let $\delta \in (0, 1/6)$, $L \ge 2$, and $\Delta := \lfloor \delta L \rfloor \ge 1$. Let $W_j$ be a dual walk inside a slab $\mathcal{S}_j := \{(i,j) \in \mathbb{Z}^2 : \tau_j \le i - j \le \tau_{j+1}\}$ of width $L_j := \tau_{j+1} - \tau_j \le L$, starting at $p_j = (x_j, y_j)$ with $\tau(p_j) = \tau_j$, ending at $q_j = (x_j', y_j')$ with $\tau(q_j) = \tau_{j+1}$, and taking $\ell_j$ left steps and $u_j$ up steps with $b_j := \ell_j + u_j \le \delta L$. Then:*
1. *Every dual vertex $(x,y)$ of $W_j$ lies in the integer rectangle*

$$
\widetilde R_j := [x_j - \ell_j,\, x_j' + \ell_j] \times [y_j' - u_j,\, y_j + u_j],
$$

*which has semi-perimeter $w(\widetilde R_j) + h(\widetilde R_j) = L_j + 2b_j \le (1 + 2\delta)L$ and all four corners in $\tau \in [\tau_j - b_j,\, \tau_{j+1} + b_j]$.*
2. *Rounding the four sides of $\widetilde R_j$ outward to the subgrid $(\Delta\mathbb{Z})^2$ (and shifting one endpoint outward by $\Delta$ if either side has length $0$) produces an integer rectangle $\widehat R_j$ with $w(\widehat R_j), h(\widehat R_j) \ge \Delta$, semi-perimeter $w(\widehat R_j) + h(\widehat R_j) \le (1 + 6\delta)L$, and every edge of $E(G(\widehat R_j))$ having dual midpoint $\tau$-value in $[\tau_j - 3\delta L,\, \tau_{j+1} + 3\delta L]$. Consequently, if two slabs $\mathcal{S}_j, \mathcal{S}_{j'}$ are separated by a full slab of width $L$, then $E(G(\widehat R_j)) \cap E(G(\widehat R_{j'})) = \varnothing$.*
3. *Deterministically,*

$$
\operatorname{score}(W_j) \le U(\widehat R_j).
\tag{4.1}
$$

*Proof.*
(1) Along the prefix from $p_j$ to $(x,y)$, $W_j$ takes at most $\ell_j$ left steps and $u_j$ up steps, so $x \ge x_j - \ell_j$ and $y \le y_j + u_j$. Along the suffix from $(x,y)$ to $q_j$, it takes at most $\ell_j$ left steps and $u_j$ up steps, so $x \le x_j' + \ell_j$ and $y \ge y_j' - u_j$. Writing $r_j, d_j$ for the right and down step counts of $W_j$, we have $x_j' - x_j = r_j - \ell_j$ and $y_j - y_j' = d_j - u_j$, whence $w(\widetilde R_j) = r_j + \ell_j \ge 0$, $h(\widetilde R_j) = d_j + u_j \ge 0$, and $w(\widetilde R_j) + h(\widetilde R_j) = r_j + d_j + \ell_j + u_j = L_j + 2b_j \le (1+2\delta)L$. The four corners have $\tau$-values $\tau_j - b_j$, $\tau_{j+1} + b_j$, $\tau_j + r_j - u_j$, and $\tau_j + d_j - \ell_j$, all lying in $[\tau_j - b_j, \tau_{j+1} + b_j]$ since $0 \le r_j, d_j \le L_j + b_j$.

(2) Each side of $\widetilde R_j$ shifts outward by at most $\Delta \le \delta L$, increasing $w + h$ by at most $4\Delta \le 4\delta L$ and shifting corner $\tau$-values by at most $2\Delta \le 2\delta L$. Thus every vertex of $\widehat R_j$—and hence the midpoint of every dual edge in $\widehat R_j$—has $\tau \in [\tau_j - 3\delta L, \tau_{j+1} + 3\delta L]$. Since $\delta < 1/6$ implies $3\delta L < L/2$, two slabs separated by a full slab of width $L$ have strictly disjoint $\tau$-midpoint intervals, hence disjoint primal edge sets $E(G(\widehat R_j)) \cap E(G(\widehat R_{j'})) = \varnothing$.

(3) Let $g^*$ be an optimal $\{0,1\}$-covering flow on $G(\widehat R_j)$ with $\operatorname{val}(g^*) = U(\widehat R_j)$. Define the dual $1$-form $\alpha(e^*) := +g^*(e)$ on forward dual steps and $\alpha(e^*) := -g^*(e)$ on backward dual steps in $\widehat R_j$. Around any $1\times 1$ dual square enclosing an interior primal vertex $v$ of $G(\widehat R_j)$, traversing clockwise (up, right, down, left) sums to

$$
-g^*(r_{\mathrm{in}}(v)) + g^*(u_{\mathrm{out}}(v)) + g^*(r_{\mathrm{out}}(v)) - g^*(u_{\mathrm{in}}(v)) = 0
$$

by flow conservation of $g^*$ at $v$. Since $\widehat R_j$ is simply connected, $\alpha = d\phi$ is exact for a potential $\phi$ on $\widehat R_j$ with $\phi(\mathrm{TL}(\widehat R_j)) = 0$. Evaluating $\phi$ along the top-then-right boundary of $\widehat R_j$ crosses precisely $d^-(T(\widehat R_j))$ forward, giving $\phi(\mathrm{BR}(\widehat R_j)) = \sum_{e\in d^-(T(\widehat R_j))} g^*(e) = \operatorname{val}(g^*) = U(\widehat R_j)$.

Prepend a monotone down-right dual path $\mathrm{TL}(\widehat R_j) \to p_j$ and append a monotone down-right dual path $q_j \to \mathrm{BR}(\widehat R_j)$ inside $\widehat R_j$ to form a walk $\widetilde W_j$ from $\mathrm{TL}(\widehat R_j)$ to $\mathrm{BR}(\widehat R_j)$. Because $g^*(e) \ge 0$ on the prepended and appended forward steps, $g^*(e) \ge \mathbf{1}_{e\in F}$ on forward steps of $W_j$, and $g^*(e) \le 1$ on backward steps of $W_j$,

$$
\operatorname{score}(W_j) = X_{\mathrm{fwd}}(W_j) - b(W_j) \le \sum_{e^* \in \widetilde W_j} \alpha(e^*) = \phi(\mathrm{BR}(\widehat R_j)) - \phi(\mathrm{TL}(\widehat R_j)) = U(\widehat R_j). \qquad \square
$$

### 4.2 Coarse-Grained Peierls A Priori Bound on Backward Steps

**Proposition 4.2 (A Priori Bound on $b(W)$).** *Set $C_0 := 1000$, $q_1 := (20\cdot 384 e)^{-2} \approx 2.295\times 10^{-9}$, and $L_0 := \lfloor q^{-1/2} \rfloor$. Define the event*

$$
\mathcal{G}_0 := \bigl\{\text{every simple } \mathrm{TL}_n \to \mathrm{BR}_n \text{ dual walk } W \in \mathcal{W}_n' \text{ with } \operatorname{score}(W) > 0 \text{ satisfies } b(W) \le C_0 n\sqrt{q}\bigr\}.
\tag{4.2}
$$

*With $c_0 := 2$, for every $q \in (0, q_1]$ and every $n \ge 4 L_0$,*

$$
\mathbb{P}(\mathcal{G}_0^c) \le 2 e^{-c_0 n\sqrt{q}}.
\tag{4.3}
$$

*Proof.* Partition any simple walk $W \in \mathcal{W}_n'$ of length $T = 2n - 2 + 2b(W)$ into $K := \lceil T / L_0 \rceil \ge K_0 := \lceil (2n-2)/L_0 \rceil$ contiguous segments of length at most $L_0$, and record the $L_0 \times L_0$ macro-cell $B_r \in \mathbb{Z}^2$ containing the starting vertex of segment $r$ ($0 \le r \le K-1$). Because $B_0$ is fixed by $\mathrm{TL}_n$ and each segment has length at most $L_0$, we have $\|B_{r+1} - B_r\|_\infty \le 1$, giving at most $9^{K-1}$ macro-trajectories $\Gamma = (B_0,\dots,B_{K-1})$, and every edge crossed by $W$ lies in the deterministic union $\mathcal{U}(\Gamma)$ of $3L_0 \times 3L_0$ boxes centered at $B_0,\dots,B_{K-1}$. Each $3L_0\times 3L_0$ box contains at most $24 L_0^2$ primal edges, so $|\mathcal{U}(\Gamma)| \le 24 K L_0^2$ and $|F \cap \mathcal{U}(\Gamma)| \preceq \mathrm{Bin}(24 K L_0^2, q)$ has mean $\mu_K \le 24 K L_0^2 q \le 24 K$. Furthermore, $2b(W) = T - (2n-2) > (K-1)L_0 - K_0 L_0$, so $b(W) \ge b_K := \max\bigl(0,\, \tfrac{1}{2}(K - K_0 - 1)L_0\bigr)$.

We apply the Chernoff bound $\mathbb{P}(\mathrm{Bin}(N,q) \ge t) \le (e\mu/t)^t$ (valid for $t \ge \mu$) in two regimes:
- *Case A ($K_0 \le K \le 2 K_0$):* Since $n \ge 4 L_0$ and $L_0 \ge \tfrac{1}{2} q^{-1/2}$, we have $K_0 \ge 8$ and $K \le 2 K_0 \le 9 n\sqrt{q}$, so $\mu_K \le 216 n\sqrt{q}$ and $\sum_{K=K_0}^{2K_0} 9^{K-1} \le \frac{1}{8}\cdot 9^{2K_0} < 9^{9 n\sqrt{q}}$. Taking $t = C_0 n\sqrt{q} = 1000 n\sqrt{q}$, the probability that some $\Gamma$ with $K \in [K_0, 2K_0]$ satisfies $|F \cap \mathcal{U}(\Gamma)| \ge 1000 n\sqrt{q}$ is at most

$$
\sum_{K = K_0}^{2 K_0} 9^{K-1} \left(\frac{216 e}{1000}\right)^{1000 n\sqrt{q}}
\le \exp\!\Bigl(\bigl(9\ln 9 + 1000\ln(0.216 e)\bigr)\, n\sqrt{q}\Bigr)
\le e^{-500 n\sqrt{q}},
$$

since $9\ln 9 + 1000\ln(0.216 e) \approx -512.70 < -500$. On the complement, any walk with $K \le 2K_0$ and $b(W) \ge 1000 n\sqrt{q}$ has $\operatorname{score}(W) = X_{\mathrm{fwd}}(W) - b(W) \le |F \cap \mathcal{U}(\Gamma)| - b(W) \le 0$.
- *Case B ($K > 2 K_0$):* Here $K - K_0 - 1 \ge K/4$ (as $K_0 \ge 8$), so $b_K \ge K L_0 / 8 \ge K / (16\sqrt{q}) \ge K$ and $e\mu_K / b_K \le 384 e \sqrt{q} \le 1/20$ (for $q \le q_1$). Moreover, $2K_0 \ge 2(2n-2)\sqrt{q} \ge 3 n\sqrt{q}$ (since $n \ge 4 L_0 \ge 4$ for $q \le q_1$) and $3\ln(20/9) \approx 2.396 > 2 = c_0$. Thus the probability that some $\Gamma$ with $K > 2K_0$ satisfies $|F \cap \mathcal{U}(\Gamma)| \ge b_K$ is at most

$$
\sum_{K > 2 K_0} 9^{K-1} \left(\frac{1}{20}\right)^{b_K} \le \sum_{K > 2 K_0} \left(\frac{9}{20}\right)^K = \frac{9}{11}\left(\frac{9}{20}\right)^{2 K_0} \le \left(\frac{9}{20}\right)^{3 n\sqrt{q}} \le e^{-c_0 n\sqrt{q}}.
$$

On the complement, every walk with $K > 2K_0$ satisfies $X_{\mathrm{fwd}}(W) < b_K \le b(W)$, hence $\operatorname{score}(W) < 0$.

Combining Cases A and B proves (4.3). $\square$

### 4.3 Modular Reduction to a Local Rectangular MGF Bound

We now reduce Theorem 1.2 (and hence the upper bound in Theorem 1.1) to a single local rectangular MGF estimate.

**Proposition 4.3 (Modular Slab-Decomposition Reduction).** *Fix $\varepsilon \in (0, 0.01)$ and set*

$$
\lambda := \varepsilon, \qquad \delta := \frac{\varepsilon}{100}, \qquad m := \left\lceil \frac{100}{\varepsilon^2} \log\frac{5}{\delta} \right\rceil, \qquad L := \left\lfloor \frac{m}{\sqrt{2q}} \right\rfloor, \qquad \Delta := \lfloor \delta L \rfloor.
\tag{4.4}
$$

*Suppose there exists $q_{\mathrm{loc}}(\varepsilon) > 0$ such that for every $q \in (0, q_{\mathrm{loc}}(\varepsilon))$ and every integer dual rectangle $\widehat R$ of dimensions $w, h \ge \Delta$ with $w + h \le (1 + 6\delta)L$,*

$$
\frac{1}{2} \log \mathbb{E}\!\bigl[e^{2\lambda U(\widehat R)}\bigr] \le \varepsilon (1 + 4\varepsilon)\, m.
\tag{4.5}
$$

*Then there exists $q_0(\varepsilon) \in (0, \min(q_1, q_{\mathrm{loc}}(\varepsilon))]$ such that for every $q \in (0, q_0(\varepsilon))$ and every $n \ge n_0(\varepsilon, q) := \max\bigl(\frac{10L}{\varepsilon},\, \frac{\log L}{\varepsilon^2\sqrt{2q}}\bigr)$,*

$$
\mathbb{P}\!\Bigl(U(n, 1-q) \ge (1 + 20\varepsilon)\cdot 2n\sqrt{2q}\Bigr) \le 4\, e^{-c(\varepsilon) n\sqrt{q}},
\tag{4.6}
$$

*with $c(\varepsilon) := \min(c_0,\, 2\sqrt{2}\,\varepsilon^2) > 0$. Consequently, if (4.5) holds for all $\varepsilon \in (0, 0.01)$, then*

$$
\limsup_{q \downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} \le 1.
\tag{4.7}
$$

*Proof.*

**Step 1 (Strict parameter hierarchy).** With $\varepsilon \in (0, 0.01)$ fixed first, $(\lambda, \delta, m)$ are fixed positive constants independent of $q$, satisfying $\delta < 10^{-4} \ll 1/6$ and $\delta m \ge 100$. Set $p_0^* := \frac{3C_0}{\delta}\sqrt{q}$. Choose $q_0(\varepsilon) \in (0, \min(q_1, q_{\mathrm{loc}}(\varepsilon), \frac{\varepsilon^2 m^2}{8}, \frac{1}{4})]$ small enough that for all $q \in (0, q_0(\varepsilon))$:
1. $L \ge (1 - \varepsilon/2) m / \sqrt{2q}$, $\Delta \ge \max(10, L_0)$, and $L_0 \ge \tfrac{1}{2} q^{-1/2}$;
2. $p_0^* \le \tfrac{1}{2}$, and the Type-2 skeleton entropy rate satisfies

$$
\frac{1 + \varepsilon}{m}\, p_0^* \log\frac{e}{p_0^*} + \frac{1}{2\sqrt{2}}\left(\frac{3C_0}{\delta m}\log(225 \delta^2 m^2) + \frac{13 C_0 \log 18}{\delta}\right)\sqrt{q} \le 0.43\, \varepsilon^2;
\tag{4.8}
$$

3. the Event $\mathcal{B}$ Chernoff ratio satisfies

$$
\frac{312 e C_0}{2\sqrt{2}\, \varepsilon \delta} \sqrt{q} \le e^{-2\varepsilon}.
\tag{4.9}
$$

Both (4.8) and (4.9) hold for all sufficiently small $q > 0$ because their left-hand sides vanish as $O_\varepsilon(\sqrt{q}\log(1/q)) \to 0$ while their right-hand sides are fixed positive constants. Fix $q \in (0, q_0(\varepsilon))$ and take $n \ge n_0(\varepsilon, q)$ (in particular, $n \ge 4 L_0$).

**Step 2 (Pigeonhole slab offset and Type-1/Type-2 decomposition).** Suppose $\mathcal{G}_0$ holds and $U(n, 1-q) \ge (1 + 20\varepsilon)\cdot 2n\sqrt{2q} > 0$, attained by a simple dual walk $W \in \mathcal{W}_n'$ with $b(W) \le C_0 n\sqrt{q}$.

For each offset $a \in \{0,\dots,L-1\}$, let $-(n-1) = \tau_0^{(a)} < \tau_1^{(a)} < \dots < \tau_J^{(a)} = n-1$ consist of the endpoints $\pm(n-1)$ together with all interior integers $\{k \in (-(n-1), n-1) : k \equiv -(n-1)+a \pmod L\}$. This partitions $\{-(n-1),\dots,n-2\}$ into $J \le \frac{2n-2}{L} + 2$ slabs $\mathcal{S}_j^{(a)}$ of widths $L_j := \tau_{j+1}^{(a)} - \tau_j^{(a)} \le L$, where every interior slab ($1 \le j \le J-2$) has exact width $L$. Let $c_j^{(a)}$ be the number of backward steps of $W$ crossing from $\tau_j^{(a)}$ to $\tau_j^{(a)} - 1$. Because $W$ is simple and $\mathrm{TL}_n$ (resp. $\mathrm{BR}_n$) is the unique vertex of $\{0,\dots,n-1\}^2$ at $\tau = -(n-1)$ (resp. $\tau = n-1$), no backward step can originate at $\tau = -(n-1)$ or $\tau = n-1$, so $c_0^{(a)} = c_J^{(a)} = 0$. Since each interior integer $k \in \{-(n-1)+1,\dots,n-2\}$ appears as a slab boundary for exactly one $a \in \{0,\dots,L-1\}$, we have $\sum_{a=0}^{L-1}\sum_{j=1}^{J-1} c_j^{(a)} = b(W)$. By the pigeonhole principle, there exists $a^* \in \{0,\dots,L-1\}$ with

$$
C_{\mathrm{tot}} := \sum_{j=1}^{J-1} c_j^{(a^*)} \le \frac{b(W)}{L} \le \frac{2\sqrt{2}\, C_0}{m}\, n q.
$$

Fix $a^*$ (writing $c_j := c_j^{(a^*)}$, with $c_0 = c_J = 0$, and $b_j := |W^- \cap \mathcal{S}_j|$). Call slab $j \in \{0,\dots,J-1\}$ **Type 1** ($j \in \mathcal{J}_{\mathrm{good}}$) if $c_j = c_{j+1} = 0$ and $b_j \le \delta L$, and **Type 2** ($j \in \mathcal{J}_{\mathrm{bad}}$) otherwise. Then

$$
J_{\mathrm{bad}} := |\mathcal{J}_{\mathrm{bad}}| \le 2 C_{\mathrm{tot}} + \frac{b(W)}{\delta L} \le \left(2 + \frac{1}{\delta}\right)\frac{b(W)}{L} \le \frac{3 C_0}{\delta m}\, n q =: k_{\max}^*.
\tag{4.10}
$$

Every edge of $W$ lies in a unique slab $\mathcal{S}_j$, and since $W$ crosses each level $k \to k+1$ one more time than $k+1 \to k$, we have $|W \cap \mathcal{S}_j| = L_j + 2b_j$.
- For each **Type-1** slab $j \in \mathcal{J}_{\mathrm{good}}$, $c_j = c_{j+1} = 0$ implies $W_j := W \cap \mathcal{S}_j$ is a single contiguous sub-walk with $b_j \le \delta L$. By Lemma 4.1, $\operatorname{score}(W_j) \le U(\widehat R_j)$, and for any $j < j'$ with $j' - j \ge 2$ the separating slab $j+1$ is an interior slab of exact width $L$, so $E(G(\widehat R_j)) \cap E(G(\widehat R_{j'})) = \varnothing$.
- For each **maximal contiguous run** $[j_1, j_2) \subseteq \mathcal{J}_{\mathrm{bad}}$, we have $c_{j_1} = c_{j_2} = 0$, so $W^{(r)} := W \cap \bigcup_{j=j_1}^{j_2-1} \mathcal{S}_j$ is a contiguous sub-walk. The total length of all Type-2 runs is

$$
T_{\mathrm{bad}} = \sum_{j\in\mathcal{J}_{\mathrm{bad}}} (L_j + 2b_j) \le J_{\mathrm{bad}} L + 2b(W) \le \left(4 + \frac{1}{\delta}\right) b(W) \le \frac{5 C_0}{\delta}\, n\sqrt{q}.
$$

Covering each run $W^{(r)}$ of length $T_r$ by $K_r := \lceil T_r / L_0 \rceil \ge 1$ segments of length $\le L_0$ yields an $L_0$-macro-walk $\Gamma^{(r)}$ with total segment count

$$
K_1 := \sum_r K_r \le \frac{T_{\mathrm{bad}}}{L_0} + J_{\mathrm{bad}} \le \frac{10 C_0}{\delta}\, nq + \frac{3 C_0}{\delta m}\, nq \le \frac{13 C_0}{\delta}\, nq =: K_{\max}^*.
$$

Setting $\mathcal{U}_{\mathrm{bad}} := \bigcup_r \mathcal{U}(\Gamma^{(r)})$, we have $|\mathcal{U}_{\mathrm{bad}}| \le 24 K_1 L_0^2 \le \frac{312 C_0}{\delta} n$, and since $W$ is simple, $\sum_r \operatorname{score}(W^{(r)}) \le |F \cap \mathcal{U}_{\mathrm{bad}}|$.

Therefore $\operatorname{score}(W) \ge (1 + 20\varepsilon)\cdot 2n\sqrt{2q}$ implies that at least one of the following events occurs:
- **Event $\mathcal{A}$:** $\sum_{j \in \mathcal{J}_{\mathrm{good}}} U(\widehat R_j) \ge (1 + 19\varepsilon)\cdot 2n\sqrt{2q}$;
- **Event $\mathcal{B}$:** $|F \cap \mathcal{U}_{\mathrm{bad}}| \ge \varepsilon \cdot 2n\sqrt{2q}$.

**Step 3 (Contiguous joint skeleton counting).** Define the subgrid rounding map $\hat v := \bigl(\Delta\lfloor v_x/\Delta\rfloor,\, \Delta\lfloor v_y/\Delta\rfloor\bigr) \in (\Delta\mathbb{Z})^2$ for any $v = (v_x, v_y) \in \mathbb{Z}^2$ (so $0 \le v_x - \hat v_x < \Delta$ and $0 \le v_y - \hat v_y < \Delta$). Count all possible joint skeletons $\Sigma = \bigl(a^*,\, \mathcal{J}_{\mathrm{bad}},\, \{\widehat R_j, \hat q_j\}_{j\in\mathcal{J}_{\mathrm{good}}},\, \{\Gamma^{(r)}, \hat p_{j_2(r)}\}_r\bigr)$ sequentially from $\mathrm{TL}_n$ to $\mathrm{BR}_n$:
1. Offset $a^*$: $L$ choices. Since $n \ge \frac{\log L}{\varepsilon^2\sqrt{2q}}$, $\log L \le 0.5\varepsilon^2 \cdot 2n\sqrt{2q}$.
2. Subset $\mathcal{J}_{\mathrm{bad}} \subseteq \{0,\dots,J-1\}$ of size $\le k_{\max} := \lfloor k_{\max}^* \rfloor$: since $J \ge \frac{2n-2}{L} \ge \frac{n\sqrt{2q}}{m}$ (for $n \ge 10$), we have $k_{\max}/J \le p_0^* \le \tfrac{1}{2}$, so $\sum_{k=0}^{\lfloor p_0^* J \rfloor} \binom{J}{k} \le \exp(J\, p_0^* \log(e/p_0^*))$.
3. Compositions $(K_1,\dots,K_R)$ of positive integers with $\sum_{r=1}^R K_r \le K_{\max} := \lfloor K_{\max}^* \rfloor$ (where $R \le J_{\mathrm{bad}}$ is determined by $\mathcal{J}_{\mathrm{bad}}$): at most $\binom{K_{\max}}{R} \le 2^{K_{\max}}$ choices.
4. Walk sequentially through slabs $j = 0,\dots,J-1$, maintaining the rounded entry anchor $\hat p_j \in (\Delta\mathbb{Z})^2$ (starting at $\hat p_0 = \widehat{\mathrm{TL}}_n$):
   - *Type-1 slab $j$:* given $\hat p_j$, the four sides of $\widehat R_j$ lie on $\Delta\mathbb{Z}$ within $2L + \Delta$ of $\hat p_j$ (at most $(5/\delta)^4$ choices) and the rounded exit anchor $\hat q_j \in \widehat R_j \cap (\Delta\mathbb{Z})^2$ has at most $(5/\delta)^2$ choices, contributing at most $(5/\delta)^6$ choices per Type-1 slab, hence at most $(5/\delta)^{6J}$ overall.
   - *Maximal Type-2 run $r$ on $[j_1(r), j_2(r))$:* the entry vertex $p_{j_1(r)} \in [\hat p_{j_1(r),x}, \hat p_{j_1(r),x}+\Delta)\times[\hat p_{j_1(r),y}, \hat p_{j_1(r),y}+\Delta)$ lies in one of at most $(\lceil \Delta/L_0 \rceil + 1)^2 \le (3\delta m)^2$ starting $L_0$-cells (as $\Delta/L_0 \le \sqrt{2}\,\delta m$ and $\delta m \ge 100$); its $K_r$ macro-steps have at most $9^{K_r}$ choices; its exit vertex $p_{j_2(r)}$ lies inside the $3L_0\times 3L_0$ box around its terminal macro-cell, determining the rounded anchor $\hat p_{j_2(r)}$ up to at most $5^2 = 25$ choices (as $L_0 \le \Delta$). Across all $R \le k_{\max}$ runs, this contributes at most $(225\delta^2 m^2)^{k_{\max}} 9^{K_{\max}}$ choices.

Because $n \ge 10 L/\varepsilon$ and $L \ge (1 - \varepsilon/2)m/\sqrt{2q}$, we have

$$
J m \le \left(\frac{2n-2}{L} + 2\right) m \le \frac{1 + 0.1\varepsilon}{1 - 0.5\varepsilon} \cdot 2n\sqrt{2q} \le (1 + \varepsilon)\cdot 2n\sqrt{2q}.
\tag{4.11}
$$

By our choice of $m$, since $0.06(1+\varepsilon) \le 0.0606 < 0.07$ for $\varepsilon \in (0, 0.01)$, we have $6J\log(5/\delta) \le \frac{6(1+\varepsilon)\log(5/\delta)}{m}\cdot 2n\sqrt{2q} \le 0.07\varepsilon^2\cdot 2n\sqrt{2q}$. Combining all factors with (4.8) yields

$$
\log |\mathcal{S}_{\mathrm{skel}}| \le (0.50 + 0.07 + 0.43)\,\varepsilon^2 \cdot 2n\sqrt{2q} = \varepsilon^2 \cdot 2n\sqrt{2q}.
\tag{4.12}
$$

**Step 4 (Exponential bound on $\mathbb{P}(\mathcal{G}_0 \cap \mathcal{A})$).** Fix a skeleton $\Sigma$ and split $\sum_{j \in \mathcal{J}_{\mathrm{good}}} U(\widehat R_j) = S_{\mathrm{even}} + S_{\mathrm{odd}}$ according to the parity of $j$. By Lemma 4.1(2), the summands in $S_{\mathrm{even}}$ are mutually independent, as are those in $S_{\mathrm{odd}}$. Applying Cauchy–Schwarz, the local MGF hypothesis (4.5), and (4.11),

$$
\log \mathbb{E}\!\bigl[e^{\lambda(S_{\mathrm{even}} + S_{\mathrm{odd}})}\bigr]
\le \sum_{j \in \mathcal{J}_{\mathrm{good}}} \frac{1}{2} \log \mathbb{E}\!\bigl[e^{2\lambda U(\widehat R_j)}\bigr]
\le J \cdot \varepsilon(1 + 4\varepsilon) m
\le \varepsilon(1 + 4\varepsilon)(1 + \varepsilon)\cdot 2n\sqrt{2q}
\le \varepsilon(1 + 6\varepsilon)\cdot 2n\sqrt{2q}.
$$

By Markov's inequality at threshold $(1 + 19\varepsilon)\cdot 2n\sqrt{2q}$ with $\lambda = \varepsilon$,

$$
\mathbb{P}\bigl(\mathcal{A}(\Sigma)\bigr) \le \exp\!\bigl(-13\varepsilon^2 \cdot 2n\sqrt{2q}\bigr).
$$

Multiplying by $|\mathcal{S}_{\mathrm{skel}}|$ from (4.12) gives $\mathbb{P}(\mathcal{G}_0 \cap \mathcal{A}) \le \exp(-12\varepsilon^2 \cdot 2n\sqrt{2q})$.

**Step 5 (Exponential bound on $\mathbb{P}(\mathcal{G}_0 \cap \mathcal{B})$).** For each fixed $\Sigma$, $\mathcal{U}_{\mathrm{bad}}$ is a deterministic set of at most $\frac{312 C_0}{\delta} n$ edges, so $|F \cap \mathcal{U}_{\mathrm{bad}}| \preceq \mathrm{Bin}\bigl(\frac{312 C_0}{\delta}n,\, q\bigr)$ with mean $\mu_{\mathrm{bad}} \le \frac{312 C_0}{\delta} n q$. Set $t_{\mathrm{bad}} := \varepsilon \cdot 2n\sqrt{2q}$. By (4.9), $e\mu_{\mathrm{bad}}/t_{\mathrm{bad}} \le e^{-2\varepsilon} < 1$ (so $t_{\mathrm{bad}} > \mu_{\mathrm{bad}}$), and Chernoff gives

$$
\mathbb{P}\bigl(\mathcal{B}(\Sigma)\bigr) \le \left(\frac{e\mu_{\mathrm{bad}}}{t_{\mathrm{bad}}}\right)^{t_{\mathrm{bad}}} \le \exp\!\bigl(-2\varepsilon^2 \cdot 2n\sqrt{2q}\bigr).
$$

Multiplying by $|\mathcal{S}_{\mathrm{skel}}|$ from (4.12) yields $\mathbb{P}(\mathcal{G}_0 \cap \mathcal{B}) \le \exp(-\varepsilon^2 \cdot 2n\sqrt{2q})$.

**Step 6 (Conclusion).** Combining Proposition 4.2 with Steps 4 and 5 gives (4.6) with $c(\varepsilon) := \min(c_0, 2\sqrt{2}\,\varepsilon^2) > 0$. Since $U(n, 1-q) \le 2n - 2 < 2n$ deterministically,

$$
\frac{\mathbb{E}[U(n, 1-q)]}{2n} \le (1 + 20\varepsilon)\sqrt{2q} + \frac{2n-2}{2n}\cdot 4 e^{-c(\varepsilon) n\sqrt{q}} \le (1 + 20\varepsilon)\sqrt{2q} + 4 e^{-c(\varepsilon) n\sqrt{q}}.
$$

Letting $n \to \infty$ first (with $q \in (0, q_0(\varepsilon))$ fixed) yields $1 - v(1-q) \le (1 + 20\varepsilon)\sqrt{2q}$. Taking $\limsup_{q\downarrow 0}$ and then letting $\varepsilon \downarrow 0$ proves (4.7). $\square$

**Remark 4.4 (Quantitative scale of $q_0(\varepsilon)$).** *The primary Section 5 martingale-peeling proof of Lemma 5.2(4) yields a **polynomial** local threshold $q_{\mathrm{loc}}(\varepsilon) = \Omega(\varepsilon^6 / \log^2(1/\varepsilon))$. Since the slab-entropy and Type-2 Chernoff requirements (4.8)–(4.9) likewise hold for $q = \Omega(\varepsilon^6 / \log^2(1/\varepsilon))$ (with $q \le q_1$ from Proposition 4.2), the resulting overall threshold $q_0(\varepsilon)$ in Theorem 1.2 scales polynomially in $\varepsilon$, although its explicit constants (notably $(4(e^{32}-1))^{-2}$ in Lemma 5.2(4) and $q_1 \approx 2.295 \times 10^{-9}$ in Proposition 4.2) still place it far outside simulable parameter ranges. By contrast, the alternative dual/Dilworth zero-collision proof in Appendix A balances a $q^{1/4}$ prefactor against $\exp(\Theta(\varepsilon m^2))$ with $m \asymp \varepsilon^{-2}\log(1/\varepsilon)$ and therefore still incurs a double-exponential threshold in $\varepsilon$. We return to finite-size behavior and global Rule BBH bounds in Section 6.*

---

## 5. Local Rectangular MGF Bound via Anisotropic Stationary Discrete Hammersley

We now verify the local MGF hypothesis (4.5) of Proposition 4.3 by constructing an explicit stationary $\{0,1\}$-covering flow on $G(\widehat R)$ using an anisotropic Bernoulli–Bernoulli discrete Hammersley process—an anisotropic edge-covering adaptation of Model 1 of Basdevant, Enriquez, Gerin, and Gouéré [BEEG16].

### 5.1 Anisotropic Rule BBH on $G(\widehat R)$

Let $\widehat R$ be an integer dual rectangle of width $w \ge 1$ and height $h \ge 1$, and write $G(\widehat R)$ in shifted primal coordinates as in Section 4.1. Partition the $2wh + w + h$ edges of $G(\widehat R)$ disjointly into:
- the $w$ top boundary edges $(x, h)\to(x, h+1)$ ($1\le x\le w$) and $h$ left boundary edges $(0, y)\to(1, y)$ ($1\le y\le h$);
- $wh$ pairwise disjoint interior edge pairs indexed by $(x,y) \in \{1,\dots,w\}\times\{1,\dots,h\}$:

$$
e_{\mathrm{bot}}(x,y) := (x, y-1) \to (x, y), \qquad e_{\mathrm{right}}(x,y) := (x, y) \to (x+1, y).
$$

For each $(x,y) \in \{1,\dots,w\}\times\{1,\dots,h\}$, set

$$
\omega_{x,y} := \mathbf{1}\{e_{\mathrm{bot}}(x,y) \in F\} \;\vee\; \mathbf{1}\{e_{\mathrm{right}}(x,y) \in F\}.
\tag{5.1}
$$

Because these edge pairs are pairwise disjoint, $\{\omega_{x,y}\}$ are i.i.d. $\mathrm{Bern}(\gamma)$ with $\gamma = 2q - q^2$.

**Definition 5.1 (Anisotropic Rule BBH).** *Given parameters $\alpha_1, \alpha_2 \in (0,1)$, construct a $\{0,1\}$-valued edge configuration $g_1^{\widehat R}$ on $G(\widehat R)$ as follows:*
1. *Boundary initialization:* sample $g_1^{\widehat R}((x,h)\to(x,h+1)) \stackrel{\mathrm{iid}}{\sim} \mathrm{Bern}(\alpha_1)$ ($1\le x\le w$) and $g_1^{\widehat R}((0,y)\to(1,y)) \stackrel{\mathrm{iid}}{\sim} \mathrm{Bern}(\alpha_2)$ ($1\le y\le h$), independently of $F$.
2. *Top-to-bottom, left-to-right sweep:* for $y = h, h-1, \dots, 1$ and $x = 1, 2, \dots, w$, read the already-assigned top and left incident edges

$$
X := g_1^{\widehat R}((x,y)\to(x,y+1)), \qquad Y := g_1^{\widehat R}((x-1,y)\to(x,y)),
$$

*and assign $X' := g_1^{\widehat R}(e_{\mathrm{bot}}(x,y))$ and $Y' := g_1^{\widehat R}(e_{\mathrm{right}}(x,y))$ by*

$$
Z := \max(X, Y, \omega_{x,y}), \qquad X' := Z - Y, \qquad Y' := Z - X.
\tag{5.2}
$$

Inspecting all five cases of $(X, Y, \omega) \in \{0,1\}^3$ confirms deterministic flow conservation, capacity $1$, and strict vertex-disjointness at every interior vertex $(x,y)$:

| $(X, Y, \omega)$ | $Z$ | $(X', Y')$ | $u_{\mathrm{in}} + r_{\mathrm{in}} = X' + Y$ | $u_{\mathrm{out}} + r_{\mathrm{out}} = X + Y'$ | Path geometry at $(x,y)$ |
| :---: | :---: | :---: | :---: | :---: | :--- |
| $(0, 0, 0)$ | $0$ | $(0, 0)$ | $0$ | $0$ | Empty vertex |
| $(0, 0, 1)$ | $1$ | $(1, 1)$ | $1$ | $1$ | Enters bottom, turns right (covers $\omega$) |
| $(1, 0, *)$ | $1$ | $(1, 0)$ | $1$ | $1$ | Straight up |
| $(0, 1, *)$ | $1$ | $(0, 1)$ | $1$ | $1$ | Straight right (jump signal propagates) |
| $(1, 1, *)$ | $1$ | $(0, 0)$ | $1$ | $1$ | Enters left, turns up (nearest particle jumps) |

Viewing $y$ decreasing from $h$ to $1$ as discrete time, a vertical particle occupies column $x$ iff $X=1$: when a closed edge ($\omega_{x,y}=1$) arrives at an empty site ($X=Y=0$), Rule BBH creates a downward particle ($X'=1$) and sends a rightward jump signal ($Y'=1$) until it collides with the nearest particle to the right ($(1,1)\mapsto(0,0)$), which jumps left to cover the closed edge. Whenever $X=1$ or $Y=1$, Rule BBH skips $\omega_{x,y}$ rather than violating capacity $1$.

### 5.2 Anisotropic Burke's Theorem, Binomial MGF, and Martingale Peeling

**Lemma 5.2 (Local Rectangular MGF Bound via Anisotropic Rule BBH).** *Let $\delta \in (0, 1/6)$, $m \ge 1$, $L := \lfloor m/\sqrt{2q} \rfloor \ge 2$, and let $\widehat R$ have integer dimensions $w, h \ge 1$ with $w + h \le (1 + 6\delta)L$. Define the anisotropic odds ratios and Bernoulli densities*

$$
s_1 := \sqrt{\gamma \frac{h}{w}}, \qquad s_2 := \sqrt{\gamma \frac{w}{h}}, \qquad \alpha_1 := \frac{s_1}{1 + s_1}, \qquad \alpha_2 := \frac{s_2}{1 + s_2},
\tag{5.3}
$$

*so that $\alpha_1, \alpha_2 \in (0,1)$ and $\frac{\alpha_1\alpha_2}{(1-\alpha_1)(1-\alpha_2)} = s_1 s_2 = \gamma$. Run Rule BBH on $G(\widehat R)$ with parameters $(\alpha_1, \alpha_2)$, and let $F_{\mathrm{bad}}(\widehat R) := \{e \in F \cap E(G(\widehat R)) : g_1^{\widehat R}(e) = 0\}$. Then:*
1. *(Anisotropic Burke invariance):* *If $(X,Y) \sim \mathrm{Bern}(\alpha_1)\otimes\mathrm{Bern}(\alpha_2)$ is independent of $\omega \sim \mathrm{Bern}(\gamma)$, then $(X',Y')$ from (5.2) satisfies $(X',Y') \sim \mathrm{Bern}(\alpha_1)\otimes\mathrm{Bern}(\alpha_2)$ independently. Consequently, $A := \sum_{x=1}^w g_1^{\widehat R}((x,0)\to(x,1)) \sim \mathrm{Bin}(w, \alpha_1)$ and $B := \sum_{y=1}^h g_1^{\widehat R}((0,y)\to(1,y)) \sim \mathrm{Bin}(h, \alpha_2)$, with $\operatorname{val}(g_1^{\widehat R}) = A + B$.*
2. *(Exact Binomial MGF bound):* *For every $\lambda > 0$,*

$$
\mathbb{E}\!\bigl[e^{2\lambda \operatorname{val}(g_1^{\widehat R})}\bigr] \le \exp\!\left(\frac{e^{4\lambda} - 1}{2}\,(w + h)\sqrt{2q}\right).
\tag{5.4}
$$

3. *(Zero-collision probability bound):*

$$
\mathbb{P}\!\bigl(F_{\mathrm{bad}}(\widehat R) \neq \varnothing\bigr) \le (w + h) q + \frac{1}{2} q\sqrt{2q}\,(w + h)^2 \le 3 m^2 \sqrt{q}.
\tag{5.5}
$$

4. *(Polynomial-threshold local MGF bound for $U(\widehat R)$):* *Let $\varepsilon \in (0, 0.01)$ and let $(\lambda, \delta, m, L, \Delta)$ be as in (4.4). Define the polynomial local threshold*

$$
q_{\mathrm{loc}}(\varepsilon) := \min\!\left(\frac{1}{4},\; \frac{(\delta m)^2}{32},\; \left(\frac{\min(\ln 2, \varepsilon)}{4 m (e^{32} - 1)}\right)^2\right) = \Omega\!\left(\frac{\varepsilon^6}{\log^2(1/\varepsilon)}\right).
\tag{5.6}
$$

*Then for every $q \in (0, q_{\mathrm{loc}}(\varepsilon))$ and every integer dual rectangle $\widehat R$ with $w, h \ge \Delta$ and $w + h \le (1 + 6\delta)L$, one has $\Delta \ge 1$ and*

$$
\frac{1}{2} \log \mathbb{E}\!\bigl[e^{2\varepsilon U(\widehat R)}\bigr] \le \varepsilon (1 + 3.5\varepsilon)\, m \le \varepsilon (1 + 4\varepsilon)\, m,
\tag{5.7}
$$

*verifying hypothesis (4.5) of Proposition 4.3.*

*Proof.*
(1) From the transition table of (5.2) and $\frac{\alpha_1\alpha_2}{(1-\alpha_1)(1-\alpha_2)} = \gamma$:
- $\mathbb{P}(X'=1, Y'=0) = \mathbb{P}(X=1, Y=0) = \alpha_1(1-\alpha_2)$;
- $\mathbb{P}(X'=0, Y'=1) = \mathbb{P}(X=0, Y=1) = (1-\alpha_1)\alpha_2$;
- $\mathbb{P}(X'=1, Y'=1) = \mathbb{P}(X=0, Y=0, \omega=1) = (1-\alpha_1)(1-\alpha_2)\gamma = \alpha_1\alpha_2$;
- $\mathbb{P}(X'=0, Y'=0) = (1-\alpha_1)(1-\alpha_2)(1-\gamma) + \alpha_1\alpha_2 = (1-\alpha_1)(1-\alpha_2)$.

Thus $(X', Y') \sim \mathrm{Bern}(\alpha_1)\otimes\mathrm{Bern}(\alpha_2)$. Inducting along the sweep order—starting from the left-then-top boundary and advancing by single-site corner flips $(Y, X) \mapsto (X', Y')$ to the bottom-then-right boundary—shows that every monotone **up-right** dual frontier from $(0,0)$ to $(w,h)$ carries mutually independent Bernoulli variables ($\mathrm{Bern}(\alpha_1)$ on vertical edges, $\mathrm{Bern}(\alpha_2)$ on horizontal edges). In particular, the bottom outputs give $A \sim \mathrm{Bin}(w, \alpha_1)$ and the left inputs give $B \sim \mathrm{Bin}(h, \alpha_2)$, with $\operatorname{val}(g_1^{\widehat R}) = \sum_{e \in d^+(S(\widehat R))} g_1^{\widehat R}(e) = A + B$.

(2) Applying Cauchy–Schwarz (using no independence between $A$ and $B$), the exact Binomial MGF, $1 + u \le e^u$, $\alpha_i \le s_i$, and AM–GM ($2\sqrt{\gamma w h} \le (w+h)\sqrt{\gamma} \le (w+h)\sqrt{2q}$),

$$
\begin{aligned}
\mathbb{E}\!\bigl[e^{2\lambda(A+B)}\bigr]
&\le \bigl(\mathbb{E}[e^{4\lambda A}]\bigr)^{1/2} \bigl(\mathbb{E}[e^{4\lambda B}]\bigr)^{1/2}
= \bigl(1 + \alpha_1(e^{4\lambda}-1)\bigr)^{w/2} \bigl(1 + \alpha_2(e^{4\lambda}-1)\bigr)^{h/2} \\
&\le \exp\!\left(\frac{e^{4\lambda}-1}{2}(w\alpha_1 + h\alpha_2)\right)
\le \exp\!\left(\frac{e^{4\lambda}-1}{2}(w s_1 + h s_2)\right)
\le \exp\!\left(\frac{e^{4\lambda}-1}{2}(w+h)\sqrt{2q}\right).
\end{aligned}
$$

(3) We bound $\mathbb{E}[|F_{\mathrm{bad}}(\widehat R)|]$ edge by edge:
- Each of the $w$ top edges (resp. $h$ left edges) is initialized independently of $F$, hence lies in $F_{\mathrm{bad}}(\widehat R)$ with probability $q(1-\alpha_1) \le q$ (resp. $q(1-\alpha_2) \le q$).
- At each interior vertex $(x,y)$, $(X,Y)$ depends only on earlier sites in the sweep, hence is independent of $(e_{\mathrm{bot}}(x,y), e_{\mathrm{right}}(x,y))$, with $X \sim \mathrm{Bern}(\alpha_1)$ and $Y \sim \mathrm{Bern}(\alpha_2)$ by part (1). When $e_{\mathrm{right}}(x,y) \in F$, we have $\omega_{x,y} = 1$, so by (5.2), $Y' = 0 \iff X = 1$, giving miss probability $q\alpha_1 \le q s_1$. Symmetrically, $e_{\mathrm{bot}}(x,y) \in F_{\mathrm{bad}}(\widehat R)$ iff $e_{\mathrm{bot}}(x,y) \in F$ and $Y = 1$, giving miss probability $q\alpha_2 \le q s_2$.

Summing over all edges and using AM–GM together with $w + h \le (1+6\delta)L \le 2L$ and $L \le m/\sqrt{2q}$,

$$
\begin{aligned}
\mathbb{P}\!\bigl(F_{\mathrm{bad}}(\widehat R) \neq \varnothing\bigr)
&\le (w + h)q + wh\, q(s_1 + s_2)
= (w + h)q + q\sqrt{\gamma}\,\sqrt{wh}\,(w + h) \\
&\le (w + h)q + \frac{1}{2} q\sqrt{2q}\,(w + h)^2
\le 2 L q + 2 q\sqrt{2q}\, L^2
\le \sqrt{2}\, m\sqrt{q} + \sqrt{2}\, m^2\sqrt{q}
\le 3 m^2 \sqrt{q}.
\end{aligned}
$$

(4) Fix $\varepsilon \in (0, 0.01)$ and $q \in (0, q_{\mathrm{loc}}(\varepsilon))$. Since $\delta = \varepsilon/100$ and $5/\delta = 500/\varepsilon > 50{,}000 > e$, we have $m \ge 100/\varepsilon^2$, so $\varepsilon m \ge 100/\varepsilon > 10{,}000$ and in particular $e^{\varepsilon m} \ge 2$. From $q < (\delta m)^2 / 32$, we obtain $\sqrt{2q} < \delta m/4$, hence $L = \lfloor m/\sqrt{2q}\rfloor > 4/\delta - 1 \ge 3/\delta$, which gives $\Delta = \lfloor \delta L \rfloor \ge 1$ and $w, h \ge 1$. Moreover, with $c_2 := q(e^{32}-1)$, the bounds $w + h \le (1+6\delta)L \le 2L \le 2m/\sqrt{2q}$ and $q/\sqrt{2q} = \sqrt{q/2} \le \sqrt{q}$ yield

$$
c_2 (w + h) = q(e^{32} - 1)(w + h) \le 2 m (e^{32} - 1)\sqrt{q} \le 4 m (e^{32} - 1)\sqrt{q} \le \min(\ln 2, \varepsilon).
\tag{5.8}
$$

We establish (5.7) in five steps without invoking any zero-collision event:

- *Step 1 (Deterministic residual bound).* Partition $F_{\mathrm{bad}}(\widehat R) = F_{\mathrm{bad}}^{\mathrm{bdry}} \cup F_{\mathrm{bad}}^{\mathrm{int}}$, where $F_{\mathrm{bad}}^{\mathrm{bdry}}$ consists of the uncovered closed edges among the $w + h$ initialized top and left boundary edges $E_{\mathrm{bdry}}(\widehat R)$, and $F_{\mathrm{bad}}^{\mathrm{int}}$ consists of the uncovered closed edges among the $2wh$ edges partitioned into the $wh$ disjoint pairs $\{e_{\mathrm{bot}}(x,y), e_{\mathrm{right}}(x,y)\}$. Because $g_1^{\widehat R}$ is a conservative $\{0,1\}$-flow on the DAG $G(\widehat R)$, its complement $\mathbf{1}_{E(G(\widehat R))} - g_1^{\widehat R}$ is also a conservative $\{0,1\}$-flow covering $F_{\mathrm{bad}}(\widehat R)$. Inductively adding one edge-disjoint $S(\widehat R) \to T(\widehat R)$ path inside the complement for each edge of $F_{\mathrm{bad}}(\widehat R)$ not yet covered raises the flow value by at most $1$ per uncovered edge, yielding deterministically

$$
U(\widehat R) \le \operatorname{val}(g_1^{\widehat R}) + |F_{\mathrm{bad}}(\widehat R)| = (A + B) + |F_{\mathrm{bad}}^{\mathrm{bdry}}| + |F_{\mathrm{bad}}^{\mathrm{int}}|.
$$

- *Step 2 (Weighted convexity of $\exp$).* Set $\theta := \varepsilon/4 \in (0, 1)$ and $t_1 := \frac{2\varepsilon}{1-\theta}$. Since $(1-\theta)t_1 = 2\varepsilon = 8\theta$, convexity of $u \mapsto e^u$ gives

$$
\mathbb{E}\!\bigl[e^{2\varepsilon U(\widehat R)}\bigr]
\le (1-\theta)\,\mathbb{E}\!\bigl[e^{t_1 (A + B)}\bigr]
+ \theta\,\mathbb{E}\!\bigl[e^{8(|F_{\mathrm{bad}}^{\mathrm{bdry}}| + |F_{\mathrm{bad}}^{\mathrm{int}}|)}\bigr].
\tag{5.9}
$$

- *Step 3 (Main flow MGF).* Applying part (2) at $2\lambda = t_1$ gives $\mathbb{E}[e^{t_1(A+B)}] \le \exp\!\bigl(\frac{e^{2t_1}-1}{2}(1+6\delta)m\bigr)$. Since $0 < 2t_1 = \frac{4\varepsilon}{1-\varepsilon/4} \le 1$ for $\varepsilon \in (0, 0.01)$, Taylor's remainder bound $e^x - 1 \le x + \frac{3}{4}x^2$ ($0 \le x \le 1$) yields

$$
\frac{1 + 6\delta}{2}\bigl(e^{2t_1} - 1\bigr)
\le \frac{1 + 0.06\varepsilon}{2}\cdot\frac{4\varepsilon(1 - \varepsilon/4) + 12\varepsilon^2}{(1 - \varepsilon/4)^2}
\le 2\varepsilon(1 + 3.5\varepsilon),
$$

where the last inequality reduces to $2\varepsilon(1+3.5\varepsilon)(1-\varepsilon/4)^2 - \frac{1+0.06\varepsilon}{2}(4\varepsilon+11\varepsilon^2) = 2\varepsilon(0.19\varepsilon - 1.8525\varepsilon^2 + 0.21875\varepsilon^3) > 0$ on $(0, 0.01)$. Hence

$$
\mathbb{E}\!\bigl[e^{t_1 (A + B)}\bigr] \le \exp\!\bigl(2\varepsilon(1 + 3.5\varepsilon)\, m\bigr).
\tag{5.10}
$$

- *Step 4 (Deterministic occupancy bound and backward-sweep martingale peeling).* Index the interior cells $k = 1,\dots,wh$ in the sweep order of Definition 5.1 (top-to-bottom $y = h,\dots,1$, left-to-right $x = 1,\dots,w$), and write $(X_k, Y_k)$ for the top and left input flow bits $(g_1^{\widehat R}((x,y)\to(x,y+1)),\, g_1^{\widehat R}((x-1,y)\to(x,y)))$ read at cell $k = (x,y)$. For each fixed row $y \in \{1,\dots,h\}$, the $w$ vertical edges $\{(x,y)\to(x,y+1) : 1\le x\le w\}$ lie inside the forward $S(\widehat R)$–$T(\widehat R)$ cut leaving $\{0,\dots,w\}\times\{0,\dots,y\}$, so $\sum_{x=1}^w X_{x,y} \le \operatorname{val}(g_1^{\widehat R}) = A + B$; symmetrically, for each fixed column $x \in \{1,\dots,w\}$, $\sum_{y=1}^h Y_{x,y} \le A + B$. Summing over all rows and columns gives the deterministic path-length occupancy bound

$$
\sum_{k=1}^{wh} (X_k + Y_k) \le (w + h)(A + B).
\tag{5.11}
$$

Let $\mathcal{F}_{k-1}$ be the $\sigma$-algebra generated by the boundary initialization and the closed-edge indicators of cells $1,\dots,k-1$. At cell $k = (x,y)$, $(X_k, Y_k)$ is $\mathcal{F}_{k-1}$-measurable, while $U_{x,y-1} := \mathbf{1}\{e_{\mathrm{bot}}(x,y) \in F\}$ and $R_{x,y} := \mathbf{1}\{e_{\mathrm{right}}(x,y) \in F\}$ are fresh i.i.d. $\mathrm{Bern}(q)$ variables independent of $\mathcal{F}_{k-1}$. By (5.2), $e_{\mathrm{bot}}(x,y)$ is uncovered iff $Y_k = 1$ and $U_{x,y-1} = 1$, and $e_{\mathrm{right}}(x,y)$ is uncovered iff $X_k = 1$ and $R_{x,y} = 1$. Thus the local missed count $B_k := \mathbf{1}\{X_k = 1,\, R_{x,y} = 1\} + \mathbf{1}\{Y_k = 1,\, U_{x,y-1} = 1\}$ sums to $|F_{\mathrm{bad}}^{\mathrm{int}}| = \sum_{k=1}^{wh} B_k$, and satisfies

$$
\mathbb{E}\!\bigl[e^{32 B_k} \mid \mathcal{F}_{k-1}\bigr]
= \bigl(1 + q(e^{32}-1)\bigr)^{X_k + Y_k}
\le \exp\!\bigl(c_2(X_k + Y_k)\bigr).
$$

Peeling backwards by iterated conditional expectations from $k = wh$ down to $k = 1$ yields $\mathbb{E}\!\bigl[\exp(\sum_{k=1}^{wh}(32 B_k - c_2(X_k+Y_k)))\bigr] \le 1$. Applying (5.11) and $c_2 \ge 0$ gives

$$
\mathbb{E}\!\Bigl[\exp\bigl(32|F_{\mathrm{bad}}^{\mathrm{int}}| - c_2(w + h)(A + B)\bigr)\Bigr] \le 1.
\tag{5.12}
$$

- *Step 5 (Residual MGF and conclusion).* Since $|F_{\mathrm{bad}}^{\mathrm{bdry}}| \le |F \cap E_{\mathrm{bdry}}(\widehat R)| \sim \mathrm{Bin}(w+h, q)$, (5.8) and $e^{16}-1 \le e^{32}-1$ yield

$$
\mathbb{E}\!\bigl[e^{16 |F_{\mathrm{bad}}^{\mathrm{bdry}}|}\bigr]
\le \bigl(1 + q(e^{16} - 1)\bigr)^{w+h}
\le \exp\!\bigl(q(e^{16} - 1)(w + h)\bigr)
\le \exp\!\bigl(c_2(w + h)\bigr) \le 2.
$$

For the interior collisions, Cauchy–Schwarz, (5.12), $c_2(w+h) \le \varepsilon < t_1$ (from (5.8)), and (5.10) give

$$
\begin{aligned}
\mathbb{E}\!\bigl[e^{16 |F_{\mathrm{bad}}^{\mathrm{int}}|}\bigr]
&\le \Bigl(\mathbb{E}\!\bigl[e^{32|F_{\mathrm{bad}}^{\mathrm{int}}| - c_2(w+h)(A+B)}\bigr]\Bigr)^{1/2}
     \Bigl(\mathbb{E}\!\bigl[e^{c_2(w+h)(A+B)}\bigr]\Bigr)^{1/2} \\
&\le \Bigl(\mathbb{E}\!\bigl[e^{t_1(A+B)}\bigr]\Bigr)^{1/2}
\le \exp\!\bigl(\varepsilon(1 + 3.5\varepsilon)\, m\bigr).
\end{aligned}
$$

Applying Cauchy–Schwarz once more and using $\sqrt{2} < 2 \le e^{\varepsilon m}$, we obtain

$$
\begin{aligned}
\mathbb{E}\!\bigl[e^{8(|F_{\mathrm{bad}}^{\mathrm{bdry}}| + |F_{\mathrm{bad}}^{\mathrm{int}}|)}\bigr]
&\le \Bigl(\mathbb{E}\!\bigl[e^{16 |F_{\mathrm{bad}}^{\mathrm{bdry}}|}\bigr]\Bigr)^{1/2}
     \Bigl(\mathbb{E}\!\bigl[e^{16 |F_{\mathrm{bad}}^{\mathrm{int}}|}\bigr]\Bigr)^{1/2} \\
&\le \sqrt{2}\,\exp\!\Bigl(\tfrac{1}{2}\varepsilon(1 + 3.5\varepsilon)\, m\Bigr)
\le \exp\!\Bigl(\bigl(\varepsilon + \tfrac{1}{2}\varepsilon(1 + 3.5\varepsilon)\bigr) m\Bigr)
\le \exp\!\bigl(2\varepsilon(1 + 3.5\varepsilon)\, m\bigr),
\end{aligned}
$$

since $1 + \frac{1}{2}(1 + 3.5\varepsilon) = 1.5 + 1.75\varepsilon \le 2(1 + 3.5\varepsilon)$. Substituting this bound and (5.10) into (5.9) gives $\mathbb{E}[e^{2\varepsilon U(\widehat R)}] \le \exp(2\varepsilon(1+3.5\varepsilon)m)$, and taking $\frac{1}{2}\log(\cdot)$ proves (5.7). $\square$

### 5.3 Proofs of Theorems 1.1, 1.2, and Corollary 1.3

*Proof of Theorems 1.1, 1.2, and Corollary 1.3.* Existence of $v(p)$ is Proposition 2.4. Combining Proposition 4.3 with Lemma 5.2 (or alternatively with Lemma A.3 in Appendix A) establishes Theorem 1.2 and the upper bound $\limsup_{q\downarrow 0}(1 - v(1-q))/\sqrt{2q} \le 1$. Combined with the matching lower bound (3.11) of Proposition 3.3, this proves Theorem 1.1. For Corollary 1.3, existence of $\mu_{\mathrm{LPP}}(q)$ is Lemma 3.1, and $M(n,q) \le U(n,1-q)$ (Proposition 2.3(3)) gives

$$
1 \le \liminf_{q\downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \le \limsup_{q\downarrow 0} \frac{\mu_{\mathrm{LPP}}(q)}{2\sqrt{2q}} \le \limsup_{q\downarrow 0} \frac{1 - v(1-q)}{\sqrt{2q}} = 1,
$$

yielding $\lim_{q\downarrow 0} \mu_{\mathrm{LPP}}(q)/\sqrt{2q} = 2$ and $\lim_{q\downarrow 0} \frac{1}{\sqrt{2q}} \lim_{n\to\infty} \frac{\mathbb{E}[U(n,1-q) - M(n,q)]}{2n} = 0$. $\square$

---

## 6. Global Discrete Hammersley Structure, Numerical Evidence, and Open Problems

### 6.1 Global Stationary Rule BBH Flow and Residual Decomposition

Running Rule BBH globally on $G_n'$ ($n \ge 3$) with isotropic parameter $\alpha := \frac{\sqrt{\gamma}}{1 + \sqrt{\gamma}}$ ($\gamma = 2q-q^2$) on the $2n-4$ initialized top and left edges of the interior $(n-2)\times(n-2)$ subgrid (and setting $g_1(e) = \mathbf{1}_{e\in F}$ on the two direct $S_n \to T_n$ corner edges, which are deterministically covered) produces a global vertex-disjoint $\{0,1\}$-flow $g_1$ on $G_n'$ with exact integrable structure. Let $H_1 := \{e \in E(G_n') : g_1(e) = 0\}$ be the complement subgraph and $F_{\mathrm{bad}} := F \cap H_1$ the set of uncovered closed edges, partitioned into $F_{\mathrm{bad}}^{\mathrm{bdry}}$ (the uncovered closed edges among the $2n-4$ initialized top and left edges) and $F_{\mathrm{bad}}^{\mathrm{int}}$ (the uncovered closed edges among the remaining $2(n-2)^2$ edges of $G_n'$, which are partitioned into the $(n-2)^2$ pairs $\{e_{\mathrm{bot}}(x,y), e_{\mathrm{right}}(x,y)\}$ for $(x,y)\in\{1,\dots,n-2\}^2$ and include the bottom and right edges incident to $S_n$ and $T_n$).

**Proposition 6.1 (Global Stationary Rule BBH and Complement Residual Decomposition).** *For every $n \ge 3$ and $q \in (0,1)$:*
1. *(Transverse independence):* *Along every monotone **up-right** dual path $W$ from $(1,1)$ to $(n-1,n-1)$ in $D_n$ (the interior $(n-2)\times(n-2)$ subgrid), the edge variables $\{g_1(e) : e \text{ crossed by } W\}$ are i.i.d. $\mathrm{Bern}(\alpha)$.*
2. *(Parallel Markov chain):* *Along any fixed column $x \in \{1,\dots,n-2\}$, the vertical edges $\{g_1((x,y)\to(x,y+1))\}_{y=n-2,\dots,0}$ (and symmetrically the horizontal edges along any fixed row $y$) form an exact stationary $2$-state Markov chain on $\{0,1\}$ with $P(1\to 0) = \alpha$, $P(0\to 1) = (1-\alpha)\gamma = \alpha^2/(1-\alpha)$, and second eigenvalue $\lambda_2 = 1 - \sqrt{\gamma}$ (parallel correlation length $\gamma^{-1/2} \sim (2q)^{-1/2}$).*
3. *(Exact flux and collision density):* *$\mathbb{E}[\operatorname{val}(g_1)] = (2n-4)\alpha + 2q \le 2n\sqrt{2q}$, $\mathbb{P}(e \in F_{\mathrm{bad}}^{\mathrm{int}}) = q\alpha \le \sqrt{2}\,q^{3/2}$ for every edge in the $2(n-2)^2$ paired interior/bottom/right edge set, and $\mathbb{E}[|F_{\mathrm{bad}}^{\mathrm{bdry}}|] = (2n-4)q(1-\alpha) \le 2nq$.*
4. *(Complement residual decomposition):* *$\mathbf{1}_{H_1} = 1 - g_1$ is a conservative $\{0,1\}$-flow on $G_n'$ containing $F_{\mathrm{bad}}$. Letting $U_{H_1}(F_{\mathrm{bad}})$ be the minimum value of a $\{0,1\}$-flow supported on $H_1$ covering $F_{\mathrm{bad}}$, one has deterministically*

$$
U(n, 1-q) \le \operatorname{val}(g_1) + U_{H_1}(F_{\mathrm{bad}}) \le 2n - 2,
\qquad
U_{H_1}(F_{\mathrm{bad}}) = \max_{S_n \subseteq A \subseteq V_n \setminus T_n} \bigl[|d^+(A) \cap F_{\mathrm{bad}}| - |d^-(A) \cap H_1|\bigr].
\tag{6.1}
$$

*Proof.* Parts (1) and (3) follow by setting $w = h = n-2$ in Lemma 5.2(1) and (3) (adding the two corner edges). For (2), the horizontal edges entering column $x$ cross a vertical dual segment (a subpath of an up-right dual path) and are therefore i.i.d. $\mathrm{Bern}(\alpha)$ by (1), independent of $\{\omega_{x,y}\}$ and of the top edge of column $x$; reading (5.2) gives $P(X'=0 \mid X=1) = \mathbb{P}(Y=1) = \alpha$ and $P(X'=1 \mid X=0) = \mathbb{P}(Y=0, \omega=1) = (1-\alpha)\gamma = \alpha^2/(1-\alpha)$, whence $\lambda_2 = (1-\alpha) - \alpha^2/(1-\alpha) = 1 - \sqrt{\gamma}$. For (4), $\mathbf{1}_{H_1}$ is conservative because $g_1$ is conservative and interior vertices have in-degree $=$ out-degree $= 2$; subtracting a maximum $\{0,1\}$-flow $f_{\mathrm{open}}^*$ in $H_1 \setminus F_{\mathrm{bad}}$ from $\mathbf{1}_{H_1}$ yields an optimal residual covering flow $g_2 = \mathbf{1}_{H_1} - f_{\mathrm{open}}^*$ on $H_1$, and max-flow/min-cut on $H_1 \setminus F_{\mathrm{bad}}$ yields the dual formula in (6.1). $\square$

Proposition 6.1(3) explains why naive unmerged collision repair fails as $n \to \infty$: since $\mathbb{E}[|F_{\mathrm{bad}}^{\mathrm{int}}|] = 2(n-2)^2 q\alpha = \Theta(n^2 q^{3/2})$, spawning one global path per collision incurs normalized excess $\Theta(nq^{3/2}) \to \infty$. Moreover, irreducible $4$-edge local bottlenecks occur at density $\Theta(q^4)$ per unit area: for any interior vertical edge $e_0 = (x,y)\to(x,y+1)$ ($2\le x\le n-3, 1\le y\le n-3$), closing the two incoming edges of $(x,y)$ and the two outgoing edges of $(x,y+1)$ forces $U = 3 > 2 = M$ locally because at most one covering path can traverse the capacity-$1$ edge $e_0$. Thus any global primal proof must merge residual demands inside $H_1$ via (6.1).

### 6.2 Numerical Evidence

Because the explicit threshold $q_0(\varepsilon)$ in Theorem 1.2 remains far below simulable scales (Remark 4.4), exact numerical simulations at moderate $(q, n)$ provide valuable complementary insight into finite-size convergence and the quantitative scaling of the non-monotone excess $U(n, 1-q) - M(n, q)$.

By Proposition 2.3(2), $V(n,p) = \min_{W \in \mathcal{W}_n'} O_{\mathrm{fwd}}(W)$ is computed exactly in $O(n^2)$ time via $0$–$1$ breadth-first search on $D_n'$ (with weight $1$ on forward open steps and weight $0$ on forward closed and all backward steps), yielding $U(n,p) = (2n-2) - V(n,p)$; on the same realizations, $M(n,q)$ is computed exactly in $O(n^2)$ time by dynamic programming. The dual $0$–$1$ BFS solver was cross-checked against primal Edmonds–Karp max-flow across $4{,}520$ realizations for $n \in \{2,\dots,15\}$ with zero mismatches.

**Fixed-$X$ scaling collapse.** Define the continuum scaling variable $X := n\sqrt{2q}$. At fixed $q = 0.05$, the normalized expectation $\mathbb{E}[U(n, 1-q)]/(2n\sqrt{2q})$ increases monotonically with $X$—from $0.8331 \pm 0.0040$ at $n=40$ ($X=12.65$, $K=400$ trials) to $0.8995 \pm 0.0030$ ($n=80$, $X=25.30$, $K=300$), $0.9435 \pm 0.0024$ ($n=160$, $X=50.60$, $K=200$), and $0.9716 \pm 0.0017$ ($n=320$, $X=101.19$, $K=120$)—reflecting the classical $O(X^{-2/3})$ Tracy–Widom finite-size deficit of the continuum Hammersley constant [BDJ99]. Holding $X$ fixed while sending $q \downarrow 0$ directly tests the scaling limit without extrapolation (Table 1, $K = 300$ trials per cell): the normalized flow stays flat across a $25$-fold reduction in $q$, with weighted log-slopes $-0.0063$ at $X=16.0$ and $-0.0001$ at $X=32.0$.

| $X_{\mathrm{target}}$ | $q$ | $n$ | $\mathbb{E}[U(n,1-q)] / (2n\sqrt{2q})$ |
| :---: | :---: | :---: | :---: |
| $16.0$ | $0.050$ | $51$ | $0.8594 \pm 0.0039$ |
| $16.0$ | $0.020$ | $80$ | $0.8605 \pm 0.0041$ |
| $16.0$ | $0.010$ | $113$ | $0.8742 \pm 0.0043$ |
| $16.0$ | $0.005$ | $160$ | $0.8705 \pm 0.0043$ |
| $16.0$ | $0.002$ | $253$ | $0.8791 \pm 0.0039$ |
| $32.0$ | $0.050$ | $101$ | $0.9225 \pm 0.0025$ |
| $32.0$ | $0.020$ | $160$ | $0.9160 \pm 0.0024$ |
| $32.0$ | $0.010$ | $226$ | $0.9126 \pm 0.0025$ |
| $32.0$ | $0.005$ | $320$ | $0.9185 \pm 0.0025$ |
| $32.0$ | $0.002$ | $506$ | $0.9218 \pm 0.0026$ |

*Table 1: Exact Monte Carlo estimates (mean $\pm$ standard error, $K = 300$ trials per cell) of $\mathbb{E}[U(n,1-q)]/(2n\sqrt{2q})$ holding $X = n\sqrt{2q}$ near nominal targets $X_{\mathrm{target}} \in \{16.0, 32.0\}$ rounded to integer $n$ (e.g., $X_{\mathrm{actual}} = 16.13$ at $q = 0.05, n = 51$).*

**Scaling and saturation of the non-monotone excess.** To disentangle $q$- and $n$-dependence of the normalized excess $e(n,q) := \mathbb{E}[U(n,1-q) - M(n,q)]/(2n)$, we ran a non-collinear $3 \times 3$ joint grid over $q \in \{0.05, 0.02, 0.01\}$ and $n \in \{80, 160, 320\}$ with $K = 800$ common-random-number trials per cell (all $9$ cells $> 1\sigma$ above zero). Fitting $\log e(n,q)$ across specifications yields a $q$-exponent $a \approx 2.0$ (range $1.96$–$2.17$):

| Regression model for $\log e(n,q)$ | $a$ ($q$-exponent) | $b$ ($\log n$) | $g$ ($1/X$) | $R^2$ | $\Delta\mathrm{AIC}$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $c + a\log q + b\log n$ | $2.171 \pm 0.066$ | $0.339 \pm 0.077$ | — | $0.9945$ | $+10.45$ |
| $c + a\log q + g/X$ | $1.993 \pm 0.042$ | — | $-10.159 \pm 1.177$ | $0.9983$ | $0.00$ |
| $c + a\log q + b\log n + g/X$ | $1.956 \pm 0.073$ | $-0.081 \pm 0.128$ | $-12.225 \pm 3.493$ | $0.9984$ | $+1.31$ |

*Table 2: Model comparison for the normalized non-monotone excess $e(n,q) = \mathbb{E}[U(n,1-q)-M(n,q)]/(2n)$ on the non-collinear joint grid ($q \in \{0.05,0.02,0.01\}$, $n \in \{80,160,320\}$, $K=800$ per cell).*

Moreover, fitting $e(n,q) = c_q + b_q/n$ at each fixed $q$ yields strictly positive $n \to \infty$ asymptotes: $c_{0.01} = 0.000174 \pm 0.000023$ ($7.7\sigma$ from $0$), $c_{0.02} = 0.000718 \pm 0.000051$ ($14.1\sigma$), and $c_{0.05} = 0.004614 \pm 0.000199$ ($23.2\sigma$). Thus, at fixed $q > 0$, the non-monotone excess does **not** vanish as $n \to \infty$; rather, it saturates at a positive constant scaling as $\Theta(q^2)$ as $q \downarrow 0$ (consistent with $c_{0.02}/c_{0.01} \approx 4.1$ and $c_{0.05}/c_{0.01} \approx 26.5$). At $q = 0.002$, $n = 250$ ($K = 2000$ trials), $M = U$ on $99.65\%$ of realizations ($7/2000$ nonzero events, each with $U - M = 1$), giving $e(250, 0.002) = 7.0 \times 10^{-6} \pm 2.6 \times 10^{-6}$ ($7\times$ the single-event resolution floor $1/(2nK) = 1.0\times 10^{-6}$, $2.65\sigma$ from $0$).

### 6.3 Open Problems

Our results leave four natural questions for future work:

1. **Sharp quantitative rate of the non-monotone excess.** Corollary 1.3 proves $\lim_{n\to\infty} \mathbb{E}[U(n,1-q) - M(n,q)]/(2n) = o(\sqrt{q})$ as $q \downarrow 0$. The empirical evidence in Section 6.2 strongly suggests the sharp rate $\Theta(q^2)$ (while the local $4$-edge bottleneck gadget of Section 6.1 occurs at spatial density $\Theta(q^4)$, upgrading isolated local gadgets to a rigorous global lower bound on $\mathbb{E}[U-M]/(2n)$ is itself open). Proving an $O(q^2)$ upper bound remains open.
2. **Second-order asymptotics of $1 - v(1-q)$.** Determine the coefficient $c_2$ in $1 - v(1-q) = \sqrt{2q} + c_2 q + o(q)$ as $q \downarrow 0$. (For comparison, Rule BBH's stationary density satisfies $\alpha = \sqrt{2q} - 2q + O(q^{3/2})$, while the geometric LPP bound of Corollary A.2 gives $\frac{\sqrt{\gamma}}{1-\sqrt{\gamma}} = \sqrt{2q} + 2q + O(q^{3/2})$.)
3. **Global residual bound for Rule BBH.** Prove directly for the single global stationary sweep $g_1$ of Proposition 6.1 that

$$
\limsup_{q \downarrow 0} \limsup_{n \to \infty} \frac{\mathbb{E}[U_{H_1}(F_{\mathrm{bad}}^{\mathrm{int}})]}{2n\sqrt{2q}} = 0.
$$

(Note that by (6.1) and Proposition 6.1(3), $U_{H_1}(F_{\mathrm{bad}}) \le U_{H_1}(F_{\mathrm{bad}}^{\mathrm{int}}) + |F_{\mathrm{bad}}^{\mathrm{bdry}}|$ deterministically with $\mathbb{E}[|F_{\mathrm{bad}}^{\mathrm{bdry}}|]/(2n\sqrt{2q}) \le \sqrt{q/2} \to 0$, so controlling $F_{\mathrm{bad}}^{\mathrm{int}}$ suffices.) Resolving this global bound directly would bypass the coarse-grained Peierls and slab-localization machinery of Section 4 for a single global stationary sweep, substantially sharpening the explicit constants behind $q_0(\varepsilon)$.
4. **Fluctuations and KPZ universality.** Does $U(n, 1-q)$ at fixed $q \in (0, 1-p_c)$ (or in the joint scaling $n \asymp q^{-1/2}$) satisfy Tracy–Widom fluctuations of order $n^{1/3}$?

---

## Appendix A. Alternative Proof of the Local MGF Bound via Geometric LPP and Dilworth's Theorem

We present a second, independent proof of hypothesis (4.5) of Proposition 4.3 using anisotropic geometric last-passage percolation (LPP) and Dilworth's theorem. In addition to providing an independent route to Theorems 1.1 and 1.2, this approach yields an explicit non-asymptotic expectation upper bound for $M(n,q)$ (Corollary A.2) and proves that $U(\widehat R) = M(\widehat R)$ with high probability on rectangles at the $O(q^{-1/2})$ scaling window (Lemma A.3).

### A.1 Anisotropic Geometric Burke's Theorem and MGF of $M(\widehat R)$

For $\rho \in (0,1)$, write $\mathrm{Geom}_0(\rho)$ for the geometric distribution on $\mathbb{Z}_{\ge 0}$ with $\mathbb{P}(\mathrm{Geom}_0(\rho) = k) = (1-\rho)\rho^k$ ($k \ge 0$), whose moment generating function is $\mathbb{E}[e^{s Z}] = \frac{1-\rho}{1-\rho e^s}$ for $\rho e^s < 1$.

**Lemma A.1 (Anisotropic Geometric Burke's Theorem and Rectangular MGF of $M(\widehat R)$).**
1. *(Single-site Burke identity):* *Let $X \sim \mathrm{Geom}_0(\rho_1)$, $Y \sim \mathrm{Geom}_0(\rho_2)$, and $\xi \sim \mathrm{Geom}_0(\gamma)$ be independent, with $\rho_1 \rho_2 = \gamma \in (0,1)$. Define*

$$
X' := (X - Y)_+ + \xi, \qquad Y' := (Y - X)_+ + \xi.
$$

*Then $(X', Y') \sim \mathrm{Geom}_0(\rho_1) \otimes \mathrm{Geom}_0(\rho_2)$ independently.*
2. *(Rectangular MGF bound):* *Let $\gamma = 2q - q^2$, $\lambda > 0$, $\delta \in (0, 1/6)$, $m \ge 1$, $L := \lfloor m/\sqrt{2q}\rfloor$, $\Delta := \lfloor \delta L\rfloor \ge \tfrac{1}{2}\delta L$, and $\rho_{\max} := \sqrt{8q/\delta}$. Suppose $\widehat R$ has integer dimensions $w, h \in [\Delta, (1+6\delta)L]$ with $w + h \le (1+6\delta)L$. If $\rho_{\max} e^{4\lambda} \le \delta$ and $2\rho_{\max} \le \delta m$, then*

$$
\mathbb{E}\!\bigl[e^{2\lambda M(\widehat R)}\bigr] \le \exp\!\left(\frac{e^{4\lambda} - 1}{2(1 - \delta)}\, (1 + 7\delta)\, m\right).
\tag{A.1}
$$

*Proof.*
(1) Fix $a, b \in \mathbb{Z}_{\ge 0}$. If $a \ge b$, then $\{X'=a, Y'=b\} = \{\xi = b,\, X - Y = a - b\}$, so

$$
\mathbb{P}(X'=a, Y'=b)
= (1-\gamma)\gamma^b \sum_{k=0}^\infty (1-\rho_1)\rho_1^{k+a-b}(1-\rho_2)\rho_2^k
= (1-\rho_1\rho_2)(\rho_1\rho_2)^b \frac{(1-\rho_1)(1-\rho_2)\rho_1^{a-b}}{1 - \rho_1\rho_2}
= (1-\rho_1)\rho_1^a \cdot (1-\rho_2)\rho_2^b.
$$

The case $b > a$ follows by symmetry.

(2) In shifted dual coordinates $\{0,\dots,w\}\times\{0,\dots,h\}$ (with boundary conventions $M(-1, j) := M(i, h+1) := -\infty$), the monotone LPP recurrence satisfies $M(0,h) = 0$ and, for $(i,j) \neq (0,h)$,

$$
M(i,j) = \max\bigl(M(i-1,j) + I_v(i,j),\; M(i,j+1) + I_h(i,j)\bigr)
\le \max\bigl(M(i-1,j),\, M(i,j+1)\bigr) + \tilde\omega(i,j),
$$

where $I_v(i,j)$ (resp. $I_h(i,j)$) is the closed indicator of the primal edge crossed by the right step $(i-1,j)\to(i,j)$ (resp. down step $(i,j+1)\to(i,j)$), set to $0$ on the boundary $i=0$ (resp. $j=h$), and $\tilde\omega(i,j) := \max(I_v(i,j), I_h(i,j))$. Because these edge pairs are pairwise disjoint across $(i,j)$, $\{\tilde\omega(i,j)\}$ are independent Bernoulli variables with parameter at most $\gamma = 2q-q^2$. Couple $\tilde\omega(i,j) \le \xi(i,j)$ with i.i.d. $\xi(i,j) \sim \mathrm{Geom}_0(\gamma)$.

Set $\rho_1 := \sqrt{\gamma h/w}$ and $\rho_2 := \sqrt{\gamma w/h}$, so $\rho_1\rho_2 = \gamma$. Since $w, h \ge \Delta \ge \tfrac{1}{2}\delta L$ and $w + h \le (1+6\delta)L \le 2L$, we have $\max(h/w, w/h) \le 4/\delta$, whence $\max(\rho_1,\rho_2) \le \sqrt{4\gamma/\delta} \le \sqrt{8q/\delta} = \rho_{\max}$. On $\{-1,0,\dots,w\}\times\{0,\dots,h+1\}$, initialize $G(-1,h+1)=0$ with i.i.d. $\mathrm{Geom}_0(\rho_1)$ top increments $X_0,\dots,X_w$ ($G(i,h+1)-G(i-1,h+1) = X_i$) and i.i.d. $\mathrm{Geom}_0(\rho_2)$ left increments $Y_0,\dots,Y_h$ ($G(-1,j)-G(-1,j+1) = Y_j$), and define $G(i,j) := \max(G(i-1,j), G(i,j+1)) + \xi(i,j)$ for $0\le i\le w$, $0\le j\le h$. By induction, $M(\widehat R) \le G(w,0)$ deterministically.

Define the top-boundary sum and **output** right-boundary increments:

$$
A := G(w, h+1) - G(-1, h+1) = \sum_{i=0}^w X_i,
\qquad
Y'_j := G(w, j) - G(w, j+1) \quad (0 \le j \le h),
\qquad
B := G(w, 0) - G(w, h+1) = \sum_{j=0}^h Y'_j.
$$

By telescoping, $G(w,0) = A + B$ **pointwise identically**. Two-level induction from part (1) shows that $(Y'_0,\dots,Y'_h) \sim \mathrm{Geom}_0(\rho_2)^{\otimes(h+1)}$:
- *Single column ($i=0$, downward induction $j = h,\dots,0$):* Starting from $X_0^{(h)} := X_0$, the cell recursion gives $X_0^{(j-1)} := G(0,j) - G(-1,j) = (X_0^{(j)} - Y_j)_+ + \xi(0,j)$ and $Y_j^{(0)} := G(0,j) - G(0,j+1) = (Y_j - X_0^{(j)})_+ + \xi(0,j)$. Since $Y_j$ and $\xi(0,j)$ are independent of $(X_0^{(j)}, Y_h^{(0)},\dots,Y_{j+1}^{(0)})$, part (1) propagates independence and marginal laws down the column, yielding $(Y_0^{(0)},\dots,Y_h^{(0)}) \sim \mathrm{Geom}_0(\rho_2)^{\otimes(h+1)}$.
- *Column induction ($i = 1,\dots,w$):* The output vector $(Y_0^{(i-1)},\dots,Y_h^{(i-1)}) \sim \mathrm{Geom}_0(\rho_2)^{\otimes(h+1)}$ depends only on columns $\le i-1$, hence is independent of $X_i$ and $\{\xi(i,j)\}_{j=0}^h$; applying the single-column step to column $i$ yields $(Y_0^{(i)},\dots,Y_h^{(i)}) \sim \mathrm{Geom}_0(\rho_2)^{\otimes(h+1)}$, and setting $i=w$ gives $(Y'_0,\dots,Y'_h) \sim \mathrm{Geom}_0(\rho_2)^{\otimes(h+1)}$.

*(Note that $A$ and $B$ are dependent; Cauchy–Schwarz uses only their marginal laws.)* Since $\mathbb{E}[e^{4\lambda Z}] = \frac{1-\rho}{1-\rho e^{4\lambda}} \le \exp\bigl(\frac{\rho(e^{4\lambda}-1)}{1-\rho e^{4\lambda}}\bigr)$ for $Z \sim \mathrm{Geom}_0(\rho)$, Cauchy–Schwarz gives

$$
\mathbb{E}\!\bigl[e^{2\lambda M(\widehat R)}\bigr]
\le \mathbb{E}\!\bigl[e^{2\lambda(A+B)}\bigr]
\le \bigl(\mathbb{E}[e^{4\lambda A}]\bigr)^{1/2} \bigl(\mathbb{E}[e^{4\lambda B}]\bigr)^{1/2}
\le \exp\!\left(\frac{e^{4\lambda}-1}{2(1-\delta)}\bigl((w+1)\rho_1 + (h+1)\rho_2\bigr)\right).
$$

Finally, AM–GM and $L\sqrt{2q} \le m$ give $(w+1)\rho_1 + (h+1)\rho_2 \le 2\sqrt{\gamma w h} + 2\rho_{\max} \le (w+h)\sqrt{2q} + \delta m \le (1+7\delta)m$, proving (A.1). $\square$

**Corollary A.2 (Non-Asymptotic Expectation Bound for $M(n,q)$).** *For every $n \ge 2$ and $q \in (0,1)$,*

$$
\mathbb{E}[M(n,q)] \le (2n - 2)\frac{\sqrt{\gamma}}{1 - \sqrt{\gamma}} \qquad (\gamma = 2q - q^2).
\tag{A.2}
$$

*Proof.* Work directly on $D_n'$ (vertices $\{0,\dots,n-1\}^2$, $\mathrm{TL}_n = (0, n-1)$, $\mathrm{BR}_n = (n-1, 0)$). Every monotone walk in $D_n'$ begins with the right step $(0, n-1) \to (1, n-1)$, no right step $(0, j)\to(1, j)$ survives in $D_n'$ for $0 \le j \le n-2$ (so $I_v(1, j) \equiv 0$), and the bottom-row vertices $(i, 0)$ for $1 \le i \le n-2$ are unreachable (setting $M(i, 0) := -\infty$ there). Set $G(0, n-1) := 0$. Along the top row $j = n-1$, draw $n-1$ i.i.d. $\mathrm{Geom}_0(\sqrt{\gamma})$ increments $X_1,\dots,X_{n-1}$ coupled so that $X_i \ge I_v(i, n-1) \sim \mathrm{Bern}(q)$ (valid since $\mathbb{P}(\mathrm{Geom}_0(\sqrt{\gamma}) \ge 1) = \sqrt{\gamma} = \sqrt{2q - q^2} \ge q$ for all $q \in (0,1)$), and set $G(i, n-1) := \sum_{r=1}^i X_r$ ($1 \le i \le n-1$). Along the auxiliary left column $i = 0$, draw $n-1$ independent i.i.d. $\mathrm{Geom}_0(\sqrt{\gamma})$ increments $Y_0,\dots,Y_{n-2}$ and set $G(0, j) := \sum_{s=j}^{n-2} Y_s \ge 0$ ($0 \le j \le n-2$). On the $(n-1)\times(n-1)$ bulk $\{1,\dots,n-1\}\times\{0,\dots,n-2\}$, run $G(i,j) := \max(G(i-1,j), G(i,j+1)) + \xi(i,j)$ with i.i.d. $\xi(i,j) \sim \mathrm{Geom}_0(\gamma)$ coupled to dominate $\tilde\omega(i,j) := \max(I_v(i,j), I_h(i,j))$ (valid since the $n-1$ top-row vertical edges and all $(n-1)^2$ bulk edge pairs are pairwise disjoint). By induction, $M(i,j) \le G(i,j)$ on $\{1,\dots,n-1\}\times\{0,\dots,n-2\}$, so $M(n,q) \le G(n-1, 0)$. By the two-level Burke induction of Lemma A.1(2) with $\rho_1 = \rho_2 = \sqrt{\gamma}$, the $n-1$ output right-boundary increments $Y'_j := G(n-1, j) - G(n-1, j+1)$ ($0 \le j \le n-2$) are i.i.d. $\mathrm{Geom}_0(\sqrt{\gamma})$. Taking expectations in the telescoping identity $G(n-1, 0) = \sum_{i=1}^{n-1} X_i + \sum_{j=0}^{n-2} Y'_j$ yields $\mathbb{E}[M(n,q)] \le (2n - 2)\frac{\sqrt{\gamma}}{1 - \sqrt{\gamma}}$. $\square$

### A.2 No-Collision Exactness Lemma and MGF of $U(\widehat R)$

**Lemma A.3 (No-Collision Exactness and Local MGF Bound for $U(\widehat R)$).** *Let $\widehat R$ be as in Lemma A.1(2) with $\delta \in (0, 0.05)$ and $L \ge 10$, and define the collision event*

$$
\mathcal{E}_{\mathrm{col}}(\widehat R) := \bigl\{\exists\, e_1 \neq e_2 \in F \cap E(G(\widehat R)) : |x_{e_1} - x_{e_2}| \le 2 \text{ or } |y_{e_1} - y_{e_2}| \le 2\bigr\},
\tag{A.3}
$$

*where $(x_e, y_e)$ denotes the tail vertex of $e$ in shifted primal coordinates. Then:*
1. *On $\mathcal{E}_{\mathrm{col}}(\widehat R)^c$, $U(\widehat R) = M(\widehat R)$ deterministically.*
2. *$\mathbb{P}(\mathcal{E}_{\mathrm{col}}(\widehat R)) \le 15 m^3 \sqrt{q}$.*
3. *Whenever $(15 m^3 \sqrt{q})^{1/2} \exp\bigl(\frac{1}{4}(e^{4\lambda}-1)m^2\bigr) \le \delta$ (in addition to the hypotheses of Lemma A.1(2)),*

$$
\frac{1}{2}\log \mathbb{E}\!\bigl[e^{2\lambda U(\widehat R)}\bigr] \le \frac{e^{4\lambda} - 1}{4(1 - \delta)}\, (1 + 7\delta)\, m + \delta.
\tag{A.4}
$$

*In particular, for $\varepsilon \in (0, 0.01)$ and $(\lambda, \delta, m)$ as in (4.4), (A.4) verifies hypothesis (4.5) of Proposition 4.3 independently of Section 5.*

*Proof.*
(1) Assume $\mathcal{E}_{\mathrm{col}}(\widehat R)^c$, so every distinct pair $e_1, e_2 \in F_{\widehat R} := F \cap E(G(\widehat R))$ satisfies $|x_{e_1} - x_{e_2}| \ge 3$ and $|y_{e_1} - y_{e_2}| \ge 3$. Equip $F_{\widehat R}$ with the strict partial order $e_1 \prec e_2 \iff (x_{e_1} < x_{e_2} \text{ and } y_{e_1} < y_{e_2})$.

- *Antichain bound:* Let $A = \{e_1,\dots,e_r\} \subseteq F_{\widehat R}$ be an antichain, ordered so that $x_{e_1} < \dots < x_{e_r}$ and $y_{e_1} > \dots > y_{e_r}$ (with gaps $\ge 3$ in both coordinates). In shifted dual coordinates $\{0,\dots,w\}\times\{0,\dots,h\}$, the dual edge $e_a^*$ ends at $(i_a^{\mathrm{end}}, j_a^{\mathrm{end}})$ with $i_a^{\mathrm{end}} = x_{e_a}$ and $j_a^{\mathrm{end}} \ge y_{e_a} - 1$, while $e_{a+1}^*$ starts at $(i_{a+1}^{\mathrm{start}}, j_{a+1}^{\mathrm{start}})$ with $i_{a+1}^{\mathrm{start}} \ge x_{e_{a+1}} - 1$ and $j_{a+1}^{\mathrm{start}} = y_{e_{a+1}}$. Thus $i_{a+1}^{\mathrm{start}} - i_a^{\mathrm{end}} \ge 2$ and $j_a^{\mathrm{end}} - j_{a+1}^{\mathrm{start}} \ge 2$, so $e_1^*,\dots,e_r^*$ lie on a single monotone down-right dual path from $(0,h)$ to $(w,0)$, giving $|A| \le M(\widehat R)$.
- *Explicit edge-disjoint routing:* By Dilworth's theorem, partition $F_{\widehat R}$ into $k \le M(\widehat R)$ chains $C_1,\dots,C_k$. For each chain $C_r = (e_1 \prec \dots \prec e_t)$ with $e_a = ((x_a,y_a)\to(x_a',y_a'))$, define an up-right path $\pi_r$ from $S(\widehat R)$ to $T(\widehat R)$:
  - if $(x_1,y_1) \in S(\widehat R)$, start at $(x_1,y_1)$; otherwise move right along row $y_1$ from $(0,y_1) \in S(\widehat R)$ to $(x_1,y_1)$;
  - traverse $e_a$, and for $a < t$ move right along row $y_a'$ from $(x_a',y_a')$ to $(x_{a+1}, y_a')$, then up along column $x_{a+1}$ to $(x_{a+1}, y_{a+1})$ (valid since $x_{a+1} \ge x_a + 3 > x_a'$ and $y_{a+1} \ge y_a + 3 > y_a'$);
  - if $(x_t',y_t') \in T(\widehat R)$, stop there; otherwise move up along column $x_t'$ to $(x_t', h+1) \in T(\widehat R)$.

  Every horizontal edge traversed by any $\pi_r$ lies on a row in $\{y_e, y_e+1\}$ for some $e \in F_{\widehat R}$, and every vertical edge lies on a column in $\{x_e, x_e+1\}$. Because $|x_{e_1}-x_{e_2}| \ge 3$ and $|y_{e_1}-y_{e_2}| \ge 3$, these row-pairs and column-pairs are pairwise disjoint across $e \in F_{\widehat R}$. Thus $\pi_1,\dots,\pi_k$ are pairwise edge-disjoint $S(\widehat R) \to T(\widehat R)$ paths covering $F_{\widehat R}$, giving $U(\widehat R) \le k \le M(\widehat R) \le U(\widehat R)$.

(2) For $\delta \in (0, 0.05)$, $w + h \le (1+6\delta)L \le 1.3 L$, and $L \ge 10$, we have $|E(G(\widehat R))| = 2wh + w + h \le \frac{1}{2}(1.3 L)^2 + 1.3 L \le 0.975 L^2 \le L^2$. Moreover, $h + 1 \le 1.3 L + 0.1 L = 1.4 L < 2L$, so for each edge $e_1$, at most $5 \cdot 2(h+1) \le 20 L$ edges satisfy $|x_{e_2}-x_{e_1}| \le 2$, and at most $20 L$ satisfy $|y_{e_2}-y_{e_1}| \le 2$. Union-bounding over at most $40 L^3$ ordered pairs gives

$$
\mathbb{P}(\mathcal{E}_{\mathrm{col}}(\widehat R)) \le 40 L^3 q^2 \le 40\left(\frac{m}{\sqrt{2q}}\right)^3 q^2 = 10\sqrt{2}\, m^3\sqrt{q} \le 15 m^3\sqrt{q}.
$$

(3) On $\mathcal{E}_{\mathrm{col}}(\widehat R)$, $U(\widehat R) \le |F_{\widehat R}| \preceq \mathrm{Bin}(L^2, q)$, so $\mathbb{E}[e^{4\lambda |F_{\widehat R}|}] \le \exp((e^{4\lambda}-1)L^2 q) \le \exp(\frac{1}{2}(e^{4\lambda}-1)m^2)$ and hence $(\mathbb{E}[e^{4\lambda |F_{\widehat R}|}])^{1/2} \le \exp(\frac{1}{4}(e^{4\lambda}-1)m^2)$. Splitting on $\mathcal{E}_{\mathrm{col}}^c$ and $\mathcal{E}_{\mathrm{col}}$ and applying Lemma A.1(2) and Cauchy–Schwarz yields

$$
\mathbb{E}\!\bigl[e^{2\lambda U(\widehat R)}\bigr]
\le \mathbb{E}\!\bigl[e^{2\lambda M(\widehat R)}\bigr] + \mathbb{P}(\mathcal{E}_{\mathrm{col}})^{1/2} \bigl(\mathbb{E}[e^{4\lambda |F_{\widehat R}|}]\bigr)^{1/2}
\le (1 + \delta)\exp\!\left(\frac{e^{4\lambda}-1}{2(1-\delta)}(1+7\delta)m\right).
$$

Taking $\frac{1}{2}\log(\cdot)$ gives (A.4). For $\varepsilon \in (0,0.01)$ and $(\lambda,\delta,m)$ as in (4.4), $\frac{e^{4\varepsilon}-1}{4(1-\delta)}(1+7\delta)m + \delta \le \varepsilon(1+2.4\varepsilon)m \le \varepsilon(1+4\varepsilon)m$, verifying (4.5). $\square$

---

## Acknowledgments

The author is deeply grateful to their parents for constant support and encouragement during the preparation of this manuscript.

**Formal verification and code availability.** The complete proofs of Theorems 1.1–1.2 and Corollary 1.3 (Sections 1–5) have been formally verified in **Lean 4.36.0** (with Mathlib), with zero `sorry`s and zero unapproved axioms: `theorem_1_2` (the entire exponential upper-tail concentration bound) depends only on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, while `theorem_1_1` and `corollary_1_3` additionally depend only on a single explicitly declared classical axiom for the Vershik–Kerov / Aldous–Diaconis limit $\lim_{m\to\infty}\mathbb{E}[L_{\mathrm{Pois}}(m)]/m = 2$ [VK77, AD95]. The Lean 4 formalization and Python simulation code are publicly available at `[TODO: GitHub repository URL]`.

**AI assistance.** Numerical simulations and the lower bound were developed with **Hy4 Flash** and **DeepSeek V4.1 Flash 1017**, while the upper bound, manuscript preparation, and Lean 4 formalization were developed with **Gemini 4 Hydrogen** and **Gemini 4 Neon**. 

This manuscript was developed with substantial AI assistance and is accordingly released as an open preprint and formal artifact, with no plans for traditional journal submission.

**Disclaimer.** This work was conducted independently by the author in a personal capacity, without the use of employer resources, and does not represent the views, sponsorship, or endorsement of Jiangsu Hengrui Pharmaceuticals Co., Ltd.

---

## References

- **[AD95]** D. Aldous and P. Diaconis, *Hammersley's interacting particle process and longest increasing subsequences*, Probab. Theory Relat. Fields **103** (1995), 199–213.
- **[AL04]** D. Aldous and J. Lenderman, *A discrete Hammersley process as an extreme case of oriented percolation flows*, Open Problems in Probability (2004), `https://www.stat.berkeley.edu/~aldous/Research/OP/hammersley_flow.html`.
- **[ADH17]** A. Auffinger, M. Damron, and J. Hanson, *50 Years of First-Passage Percolation*, University Lecture Series, Vol. 68, American Mathematical Society, Providence, RI, 2017.
- **[BDJ99]** J. Baik, P. Deift, and K. Johansson, *On the distribution of the length of the longest increasing subsequence of random permutations*, J. Amer. Math. Soc. **12** (1999), no. 4, 1119–1178.
- **[BEEG16]** A.-L. Basdevant, N. Enriquez, L. Gerin, and J.-B. Gouéré, *Discrete Hammersley's lines with sources and sinks*, ALEA Lat. Am. J. Probab. Math. Stat. **13** (2016), no. 1, 33–52.
- **[BG90]** C. Bezuidenhout and G. Grimmett, *The critical contact process dies out*, Ann. Probab. **18** (1990), no. 4, 1462–1482.
- **[BM05]** T. Bodineau and J. B. Martin, *A universality property for last-passage percolation paths close to the axis*, Electron. Commun. Probab. **10** (2005), 105–112.
- **[CG05]** E. Cator and P. Groeneboom, *Hammersley's process with sources and sinks*, Ann. Probab. **33** (2005), no. 3, 879–903.
- **[Dur84]** R. Durrett, *Oriented percolation in two dimensions*, Ann. Probab. **12** (1984), no. 4, 999–1040.
- **[FM06]** P. A. Ferrari and J. B. Martin, *Multiclass processes, dual points and M/M/1 queues*, Markov Process. Related Fields **12** (2006), no. 2, 175–201.
- **[GK84]** G. R. Grimmett and H. Kesten, *First-passage percolation, network flows and electrical resistances*, Z. Wahrsch. Verw. Gebiete **66** (1984), 335–366.
- **[Gro01]** P. Groeneboom, *Ulam's problem and Hammersley's process*, Ann. Probab. **29** (2001), no. 2, 683–690.
- **[Ham72]** J. M. Hammersley, *A few seedlings of research*, Proc. Sixth Berkeley Symp. Math. Statist. Probab., Vol. 1, Univ. California Press, Berkeley, 1972, pp. 345–394.
- **[Kes87]** H. Kesten, *Surfaces with minimal random weights and maximal flows: a higher dimensional version of first-passage percolation*, Illinois J. Math. **31** (1987), no. 1, 99–166.
- **[LS77]** B. F. Logan and L. A. Shepp, *A variational problem for random Young tableaux*, Adv. Math. **26** (1977), 206–222.
- **[Mar04]** J. B. Martin, *Limiting shape for directed percolation models*, Ann. Probab. **32** (2004), no. 4, 2908–2937.
- **[Sep97]** T. Seppäläinen, *Increasing sequences of independent points on the planar lattice*, Ann. Appl. Probab. **7** (1997), no. 4, 886–898.
- **[Sep98]** T. Seppäläinen, *Exact limiting shape for a simplified model of first-passage percolation on the plane*, Ann. Probab. **26** (1998), no. 3, 1232–1250.
- **[VK77]** A. M. Vershik and S. V. Kerov, *Asymptotics of the Plancherel measure of the symmetric group and the limiting form of Young tables*, Soviet Math. Dokl. **18** (1977), 527–531.
