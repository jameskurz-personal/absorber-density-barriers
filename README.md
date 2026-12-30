# Absorber Densities of Graphs and Hypergraphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

When four-cycles nearly cover a network, a small reserve of edges can help finish the job. The reserve must split into four-cycles both alone and with the leftover edges. The density needed for this flexibility can come arbitrarily close to two, but sometimes it must exceed two.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 formalization](lean/) · [Verification scripts](verify/)

## Main results

For a finite simple $r$-uniform hypergraph $F$ ($r \ge 2$), an absorber for an $F$-divisible remainder $L$ is an $r$-graph $A$ in which $V(L)$ is an independent set and both $A$ and $A \cup L$ decompose into edge-disjoint copies of $F$. The absorber density $d_{\mathrm{abs}}^{[r]}(F)$ is the infimum of densities $d$ that permit bounded-size absorbers for all divisible remainders on prescribed root sets.

- **Graph cycles and hypergraph overlap cycles (Theorem 2).** For every graph cycle $C_b$ ($b \ge 3$), $d_{\mathrm{abs}}(C_b) = b/(b - 2)$, and this infimum is not attained on cycle remainders $C_{kb}$ ($k \ge 2$). For $r$-uniform cycles $C_b^{(r,\ell)}$ of length $b \ge 3$ with consecutive overlap $1 \le \ell < r/2$, the density is $b/[b(r - \ell) - 2\ell]$, unattained on $C_{2b}^{(r,\ell)}$. At half overlap ($r = 2\ell$, $\ell \ge 2$), the same formula holds for bundled divisible remainders, while for unrestricted legal remainders and $b > 6\ell$ the density exceeds it, with $d_{\mathrm{abs}}^{[2\ell]}(C_b^{(2\ell,\ell)}) \ge 1/(\ell - 1/3)$. Graph cycles are formalized in Lean 4.37.0; the $r$-uniform overlap-cycle theorems are proved on paper and cross-checked with exact integer max-flow scripts.
- **Motifs with a pendant edge (Theorem 1 & Corollary 1.1).** Suppose $F$ has at least two edges, no isolated vertices, and a pendant edge meeting another edge of $F$. Then $d_{\mathrm{abs}}^{[r]}(F) = m_r(F)$, the copy-containment floor. This infimum is attained whenever $m_r(F) > 1/(r - 1)$ (for example, the paw graph attains $2$). Linear $r$-uniform hypertrees equal $1/(r - 1)$ and are unattained on an $e(F)$-edge matching. In particular, letting $K_q^+$ denote $K_q$ with one pendant edge ($q \ge 3$), $d_{\mathrm{abs}}(K_q^+) = (q + 1)/2$ (attained) whereas $d_{\mathrm{abs}}(K_q) = q$ (not attained): absorber density is not monotone under taking supergraphs, and adding one pendant edge nearly halves it. Formalized in Lean 4.37.0.
- **Bipartite graphs, hypergraph cliques, and simplices (Theorem 3).** For every $t \ge 2$, $d_{\mathrm{abs}}(K_{2,t}) = 2$ (unattained on $C_{4t}$; formalized in Lean 4.37.0), while for every $s \ge 3$, $2s^2/(3s - 1) \le d_{\mathrm{abs}}(K_{s,s}) < s$ (refuting $d_{\mathrm{abs}}(K_{s,s}) = s$, with $9/4 \le d_{\mathrm{abs}}(K_{3,3}) \le 318/109$). For fixed $r \ge 3$ as $q \to \infty$, $d_{\mathrm{abs}}^{[r]}(K_q^{(r)}) = (2/r! + o_r(1))q^{2r - 3}$ and rooted degeneracy satisfies $D_{\mathrm{deg}}(K_q^{(r)}) = (2/(r - 1)! + o_r(1))q^{2r - 3}$, with $D_{\mathrm{deg}}(K_{r + 1}^{(r)}) = r \cdot 2^{r - 1}$ for all $r \ge 2$. For simplices, $d_{\mathrm{abs}}^{[r]}(K_{r + 1}^{(r)}) = (1 - O(1/r))(2^r - 1)$ (exact $2^r - 1$ in the balanced partite setting), and $1087/164 \le d_{\mathrm{abs}}^{[3]}(K_4^{(3)}) \le 7$. Except for $K_{2,t}$ and supporting simplex arithmetic lemmas, these results are proved on paper.

For the separate paper on graph cliques ($d_{\mathrm{abs}}(K_q) = q$ for all $q \ge 3$), see [`clique-absorber-density`](https://github.com/jameskurz-personal/clique-absorber-density).

## Running the checks

```sh
./verify_all.sh --python-only
```

To run the Lean 4.37.0 build, kernel replay, axiom audit, and statement comparison (requires [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh --lean-only
```

To rebuild the manuscript PDF with [tectonic](https://tectonic-typesetting.github.io):

```sh
cd paper && tectonic -X compile paper.tex --keep-logs
```

## Layout

- [`paper/`](paper/): Manuscript source (`paper.tex`) and compiled PDF (`paper.pdf`).
- [`lean/`](lean/): Lean 4.37.0 formalization of the pendant-edge dichotomy, graph cycles, $K_{2,t}$, related graph-clique extensions, and simplex arithmetic lemmas, with its own [`lean/verify_all.sh`](lean/verify_all.sh). Section 9 of the paper documents exact module coverage.
- [`verify/`](verify/): Ten deterministic Python and C++17 verification scripts invoked by [`verify_all.sh`](verify_all.sh).

## About

**Scope.** The Lean 4.37.0 library proves the pendant-edge dichotomy (`PendantEdgeDichotomy.lean`), exact graph cycles $C_b$ (`CycleDensityBarrier.lean`), exact $K_{2,t}$ (`EvenBipartiteBarrier.lean`), related graph-clique extensions, and conditional simplex arithmetic lemmas (`SimplexHypergraphBarrier.lean`). The $r$-uniform overlap-cycle theorems, $r = 2\ell$ boundary separation, $K_{s,s} < s$, hypergraph clique and degeneracy asymptotics, unrestricted simplex density bounds, and $K_4^{(3)} \ge 1087/164$ are proved on paper and tested on finite instances by the scripts in `verify/`.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof discovery, exposition, verification scripts, and Lean code. I have not checked every line of the proofs by hand, and the paper-only theorems have not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code and Lean files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff). Earlier v1.0.0 deposits: [Zenodo 10.5281/zenodo.25770612](https://doi.org/10.5281/zenodo.25770612) and [Hexagon 2612.11585](https://hexagonmath.org/2612.11585).
