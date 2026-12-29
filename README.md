# How Sparse Can an Absorber Be? Exact Thresholds, Rooted Degeneracy, and Hypergraph Barriers

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher

![Social Preview](assets/social-preview.png)

## Why This Matters

Try splitting a large network into identical small shapes, such as triangles, loops of five, or higher-order blocks joining three or more points at once. You can pack almost every link greedily, yet the last few leftover links rarely fit together on their own. Modern combinatorial design methods solve this by setting aside a small switching structure called an *absorber* in advance: it can be decomposed into copies of the target shape by itself, and it can also be decomposed together with any small leftover.

In a sparse random network, there is a hard limit: an absorber that packs too many links into too few vertices simply will not appear. Earlier work by Delcourt, Kelly, and Postle (`arXiv:2402.17857`) introduced the absorber density threshold for graph cliques, and our companion work settled every graph clique at `d = q`, while leaving general graphs and higher-order hypergraphs open. Henderson and Postle (`arXiv:2512.04071`) also pointed out a full power-of-$q$ gap in the rooted degeneracy of hypergraph absorbers, where the sparsest known constructions grew like $q^{2r-2}$ against a suspected limit of $q^{2r-3}$.

This paper uncovers a sharp structural split across all graphs and uniform hypergraphs. Whenever a target shape has a single dangling (pendant) edge attached to the rest of the shape, the absorber limit collapses all the way to the trivial copy-containment baseline and is even achieved exactly. Once every edge is locked inside higher-degree structure, hidden trades take over: we pin down exact thresholds for all graph cycles, loose hypergraph cycles, and $K_{2,t}$, refute the natural expectation $d_{\mathrm{abs}}(K_{s,s}) = s$ for every $s \ge 3$ (starting with $K_{3,3} \le 318/109 < 3$), close the hypergraph rooted-degeneracy scaling gap (with an exact unrestricted formula for every simplex), determine the leading hypergraph clique density in every uniformity, determine the unrestricted simplex density threshold asymptotically across all dimensions as $(1 - O(1/r))(2^r - 1)$, and establish sharp new barriers for tetrahedra and $K_5^{(3)}$.

## Main Results

- **Universal pendant-edge dichotomy (Theorem 1):** For every graph or $r$-graph $F$ ($r \ge 2$, $e(F) \ge 2$, no isolates) containing a pendant edge meeting another edge, $d_{\mathrm{abs}}^{[r]}(F) = m_r(F)$, and the value is **attained** whenever $m_r(F) > 1/(r - 1)$ (for example, the paw graph attains $2$). Linear $r$-uniform hypertrees equal $1/(r - 1)$, unattained.
- **Exact graph and loose hypergraph cycles (Theorem 2):** Determines $d_{\mathrm{abs}}(C_\ell) = \frac{\ell}{\ell - 2}$ for every $\ell \ge 3$ (unattained, with optimal linear absorber order $O_\ell(m(1 + 1/\varepsilon))$ for $\ell \ge 4$) and $d_{\mathrm{abs}}^{[r]}(C_\ell^{(r),\mathrm{loose}}) = \frac{\ell}{\ell(r - 1) - 2}$ for every $\ell \ge 3, r \ge 3$ (unattained).
- **Complete bipartite classification, refutation of $d_{\mathrm{abs}}(K_{s,s}) = s$, and diamond $K_4^-$ (Theorem 3):** Proves exact $d_{\mathrm{abs}}(K_{2,t}) = 2$ for every $t \ge 2$ (even and odd, unattained), $d_{\mathrm{abs}}(K_{s,t}) \le s$ for all $t \ge s \ge 2$ (so $d_{\mathrm{abs}}(K_{s,t}) \to s$ as $t \to \infty$), and $\frac{2s^2}{3s - 1} \le d_{\mathrm{abs}}(K_{s,s}) < s$ for every $s \ge 3$, refuting $d_{\mathrm{abs}}(K_{s,s}) = s$, with certified bounds $\frac{9}{4} \le d_{\mathrm{abs}}(K_{3,3}) \le \frac{318}{109} < 3$, $d_{\mathrm{abs}}(K_{4,4}) \le \frac{53}{14}$, and $d_{\mathrm{abs}}(K_{5,5}) \le \frac{227}{49}$. Also tightens the diamond to $2 \le d_{\mathrm{abs}}(K_4^-) \le 3$.
- **Hypergraph clique density, trade volume, and $K_5^{(3)}$ (Theorem 4):** For fixed $r \ge 3$ as $q \to \infty$, proves $d_{\mathrm{abs}}^{[r]}(K_q^{(r)}) = (2/r! + o_r(1))q^{2r-3}$ and minimum strength-$t$ Steiner trade volume $\nu_t(k) = (2 + o_t(1))k^{t-1}$ ($t \ge 3$), alongside the exact closed-form prime-power suspension bound $D_{\mathrm{sus}}$ and sharpened finite bounds $\frac{66}{5} \le d_{\mathrm{abs}}^{[3]}(K_5^{(3)}) \le \frac{230}{13}$ ($\frac{66}{5}$ inadmissible).
- **Rooted degeneracy of hypergraph absorbers (Theorem 5):** Closes the scaling gap noted by Henderson and Postle (`arXiv:2512.04071`), proving $D_{\mathrm{deg}}(K_q^{(r)}) = (2/(r - 1)! + o_r(1))q^{2r-3}$ as $q \to \infty$ (fixed $r \ge 3$) and the exact unrestricted simplex value $D_{\mathrm{deg}}(K_{r+1}^{(r)}) = r \cdot 2^{r-1}$ for every $r \ge 2$.
- **Asymptotically exact unrestricted simplex density and balanced partite equality (Theorem 6):** Proves $\frac{r + 1}{r + 12.71}\,2^r \le d_{\mathrm{abs}}^{[r]}(K_{r+1}^{(r)}) \le 2^r - 1$ for all $r \ge 3$ (lower endpoint inadmissible), establishing $d_{\mathrm{abs}}^{[r]}(K_{r+1}^{(r)}) = (1 - O(1/r))(2^r - 1)$ via Kasami--Tokura pair-factor structure and overlap charging (the finite formula beats the $\frac{3}{2}$ factor from $r \ge 18$ onward, exceeding $\frac{7}{8}2^r$ at $r \ge 79$ and $\frac{15}{16}2^r$ at $r \ge 175$), together with exact balanced $(r + 1)$-partite equality $d_{\mathrm{abs}}^{\mathrm{part}}(K_{r+1}^{(r)}) = 2^r - 1$ (unattained, via an elementary anchor lift).
- **Unrestricted tetrahedron barrier $\frac{1087}{164}$ and nonadjacent-singularity theorems (Theorem 7):** Raises the unrestricted $K_4^{(3)}$ barrier to $e \ge 4 + \frac{1087}{164}(v - 4)$ ($d_{\mathrm{abs}}^{[3]}(K_4^{(3)}) \ge 6 + \frac{103}{164} \approx 6.62805$, lifting $K_5^{(4)}$ to $\frac{3589}{328} \approx 10.94207$) via a local three-sheeted cover pivot lemma, proves sharp slope $7$ under seam-edge hypothesis (H), and uses Kalai--Nevo--Novik $(2, 2)$-bipartite rigidity to prove $e \ge \frac{62}{9}v - 24$ ($e \ge \frac{104}{15}v - 24$ for $\mathbb{R}P^2$ links) and $\varphi \ge 4B - 3L - \rho/2 \ge B - \rho/2$ (exact slope $7$ whenever $\rho \le 2B$) for unpinched nonadjacent singularities.
- **Exact all-$q$ mixed-trade stability for graph cliques (Theorem 8):** Complementing $d_{\mathrm{abs}}(K_q) = q$, proves $2e(G) - 2qv(G) \ge q(q - 7)$ for every mixed simple edge-connected closed $K_q$-trade ($q \ge 4$, $b > 0$), attained with equality for every $q \ge 4$.

## Repository Layout

- [paper/paper.tex](paper/paper.tex) and [paper/paper.pdf](paper/paper.pdf): Complete self-contained manuscript.
- [verify/verify_all.sh](verify/verify_all.sh): Single-command runner executing all five deterministic standard-library Python suites under `python3 -B -W error`:
  - `verify_cycles_and_bipartite.py`: Subdivided-octahedron cycle trades ($\ell = 3..40$), linear Euler-tour $C_\ell$ absorbers ($\ell = 4..11$), $K_{2,t}$ Euler-tour transformers ($t = 2..6$), and $K_{2,3}$ binary-rank checks.
  - `verify_mixed_and_strips.py`: Both parametric $b = 1$ mixed-trade sharpness families ($q = 4..14$), $335{,}160$ reciprocal credit profiles ($q = 9..40$), and $12$ linear strip star transformers.
  - `verify_hypergraph_and_simplex.py`: Cross-polytope parity sums ($r = 3..5$), $\mathbb{F}_p$ polynomial suspensions and hinge chains, exact $\mathbb{F}_4$ $K_5^{(3)}$ subset zeta transform, simplex zeta-transform chains ($r = 2..6$), balanced partite anchor lifts, and $10$ holonomy cover stress tests.
  - `verify_degeneracy_and_129_20.py`: Connector-first rooted degeneracy hinges ($r = 2..7$ simplices and $\mathbb{F}_p/\mathbb{F}_4$ polynomials), $3$-spoke cone-stress rank certificates on $7$- and $13$-vertex $\mathbb{R}P^2$ and $7$-vertex torus links, exact rational discharging tables, Reed--Muller / Krotov volume gap checks, and hypothesis-(H) credit positivity.
  - `verify_pendant_bipartite_and_barriers.py`: Exact $2^{18}$ subset zeta transform of the $18$-vertex $\mathbb{F}_2^2 \times \mathbb{F}_2^2$ $K_5^{(3)}$ suspension ($230/13$ rooted at all $48$ blocks, $239/15$ ordinary), exact rational elimination certificate for $K_4^{(3)} \ge 1087/164$ and $K_5^{(4)} \ge 3589/328$, exact $H_d < 11.71$ and overlap-charging checks ($d = 4..512$), Kalai--Nevo--Novik slope checks ($62/9, 104/15$), pendant-edge exact-attainment absorbers (paw graph, $3$-graph, and hypertree), loose $r$-cycle parity chains, $K_{s,s}$ exact max-flow cuts ($38/13, 318/109, 53/14, 227/49$), $K_{s,s}$ cluster-inequality exact fraction sweep ($49{,}000$ checks), sparse $K_{3,3}$ slope-$18/7$ trades, and $K_4^-$ tube checks.
- [CITATION.cff](CITATION.cff), [LICENSE](LICENSE), and [.github/workflows/verify.yml](.github/workflows/verify.yml): Citation metadata, dual MIT / CC BY 4.0 license, and CI checks.

## Reproducing Locally

```sh
bash verify/verify_all.sh
```

To rebuild the manuscript PDF:

```sh
cd paper && tectonic -X compile paper.tex --keep-logs
```

## About, Scope, and Disclosure

The proofs in this manuscript are written for human readers and cross-checked on finite instances by [verify/verify_all.sh](verify/verify_all.sh) (with the four finite numerical maxima $318/109, 53/14, 227/49$, and $230/13$ certified by exact integer max-flow and exact $2^{18}$ subset zeta transforms). The related baseline theorem $d_{\mathrm{abs}}(K_q) = q$ ($q \ge 3$) from an earlier companion paper has an unconditional Lean 4 formalization; the new results of this paper are proved on paper and checked in Python, not formalized in Lean 4.

James Kurz set the research program and sequence of goals, designed the adversarial multi-model verification workflow, and made all decisions on mathematical scope and standards. AI systems across independent model families (Anthropic, OpenAI, Google, and xAI) produced most of the written proofs, exposition, and deterministic Python verification scripts, with separate model families acting as adversarial referees and literature auditors. The author has not checked every line of every written proof by hand, and the manuscript has not yet undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.
