# Square-Root-Degree Boolean Hasse Interpolation and Dense-Support Barriers for Binary Goppa and Alternant Codes

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID: [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu (ORCID: [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669))

## Overview

This repository accompanies the preprint *Square-Root-Degree Boolean Hasse Interpolation and Dense-Support Barriers for Binary Goppa and Alternant Codes* (`manuscript/goppa-boolean-hasse-barriers.pdf`). It establishes coding-theoretic and algebraic-geometry barriers for hold-out Boolean Hasse interpolation ($d = u + 1$) across uniform binary codes, sparse and dense irreducible binary Goppa codes, and dense random-multiplier alternant codes:

1. **Square-Root-Degree Simultaneous Interpolation for Uniform Codes (Theorem 1.1):** Via recursive hereditary standard-monomial compression on the common zero set of $K_T(d, u)$ and independent-tuple layer completion, every fixed rate $0 < R < 1$ and $0 < c < 1$ achieves simultaneous scalar separation of all $n$ columns for every $3 \le d \le c k / \sqrt{n}$ with failure probability $\exp(-\Omega_c(\sqrt{n}))$ (breaking the split-product ceiling $d(\delta - 1) \le n - 1$). At $[131072, 32768]$, certified failure is at most $2^{-147}$ through $d = 64$ and $2^{-26}$ through $d = 80$.
2. **Two-Sided Growing-Multiplicity Barrier for Sparse Irreducible Goppa Codes (Theorem 1.2):** Via a Fourier random-subcode transfer lemma, for every fixed rate $0 < R < 1$, every fixed monic irreducible $g$ of degree $2 \le t = o(\sqrt{n})$, and uniform distinct support, both structured and matching uniform codes achieve exact full scalar image $\mathbb{F}_2^h$ through $d \le c_R \sqrt{n}/t$ with failure $\exp(-\Omega_R(\sqrt{n}))$.
3. **Dense Irreducible Binary Goppa Codes Beyond Hasse--Weil (Theorems 1.3 and 4.3):** Using an exact polynomial-derivative incidence moment $\mathbb{E}_g[2^{r - \operatorname{rank} H_b(g)}] \le M_b = O(b)$, two independent proofs (Edmonds' matroid base-packing on a score-maximizing core and diminishing marginal rank increments) show that at $R > 1 - 1/s$ ($s \ge 3$), all but $O(\log n)$ original physical columns of the unmodified dense irreducible Goppa code simultaneously admit exact degree-$d$ scalar separators for all $3 \le d \le s$, any fixed spanning holdout of size $h = o(n/\log n)$ has exact full scalar image with probability $1 - o(1)$, and for $s \ge 4$ cubic gradient rank loss is $O(k_* \log n)$. At full-support $n = q = 8192, t = 128$, at least $7{,}817$ of $8{,}192$ original columns separate simultaneously at $d = 3$ with probability $\ge 1 - 2^{-40}$, and each fixed column succeeds with probability $> 99.16\%$.
4. **Exact Three-Block Cubic Formula, Quartic Counterexample, Determinantal Families, and Dense Alternants (Theorem 1.4 and Corollary 1.5):** Exact cubic training rank $ka - 2z_T$ under three full-column-rank blocks, a Lean-checked quartic counterexample ($25$ vs. $23$ at $k = 7$), positive-rate symmetric determinantal matrix-pencil families reaching $u = \Theta_R(\sqrt{n})$ (illustrated by $[32, 15, 8]$ at $(5, 4)$), and exponential two-sided dense-support barriers for random-multiplier alternant codes across all five Classic McEliece lengths (with exception probabilities between $2^{-275}$ at length $4{,}608$ and $2^{-1052}$ at length $8{,}192$).

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the growing-multiplicity and dense-support Boolean Hasse interpolation problem, directed the proof strategy, and take full responsibility for the mathematical content of the paper. AI assistants (Codex and Antigravity) contributed substantially to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## Repository Layout

- `manuscript/goppa-boolean-hasse-barriers.tex` -- LaTeX source (zero warnings under Tectonic).
- `manuscript/goppa-boolean-hasse-barriers.pdf` -- Compiled 15-page preprint.
- `lean/` -- 17 Lean 4 modules (`round5/BlockLemmas.lean`, 8 `round6/` modules, 8 `round7/` modules) totaling 110 named theorem declarations with zero `sorry` and zero custom axioms.
- `verification/` -- Dual C++20, Python, and Ruby verification scripts and exact numerical result tables (including the dual census of all $178{,}951{,}344$ monic irreducible sextics over $\mathbb{F}_{32}$).

## License

- Manuscript (`manuscript/`): CC BY 4.0.
- Lean 4 proofs and verification scripts (`lean/`, `verification/`): MIT License.
