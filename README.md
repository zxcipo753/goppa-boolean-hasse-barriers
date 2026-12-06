# Square-Root-Degree Boolean Hasse Interpolation and Dense-Support Barriers for Binary Goppa and Alternant Codes

Qian Peng and Peiwei Wu. *Square-Root-Degree Boolean Hasse Interpolation and Dense-Support Barriers for Binary Goppa and Alternant Codes*. Version 1.0.2, December 2026. [https://doi.org/10.5281/zenodo.24890858](https://doi.org/10.5281/zenodo.24890858).

Qian Peng, corresponding author ([email](mailto:qianpeng@student.unimelb.edu.au), [ORCID](https://orcid.org/0009-0009-2486-2485)), and Peiwei Wu ([ORCID](https://orcid.org/0009-0008-3096-1669)).

[Manuscript (PDF)](manuscript/goppa-boolean-hasse-barriers.pdf) · [LaTeX source](manuscript/goppa-boolean-hasse-barriers.tex) · [Release files](https://github.com/zxcipo753/goppa-boolean-hasse-barriers/releases/tag/v1.0.2)

## Results

For a uniform binary code at a fixed rate, every column admits a scalar separator simultaneously for degrees $3\le d\le ck/\sqrt n$, where $0<c<1$ is fixed. A subcode argument transfers the result to sparse irreducible Goppa codes through degree $c_R\sqrt n/t$.

For dense irreducible Goppa codes, fix the support and choose the irreducible polynomial at random. If $s\ge3$ is fixed and the limiting design rate exceeds $1-1/s$, all but $O(\log n)$ columns are simultaneously separable in degrees three through $s$ with high probability. A separate bound applies to a prescribed holdout of $h=o(n/\log n)$ positions when the support is randomly ordered or is the entire field. The argument allows rank-deficient binary check matrices.

The paper also treats independent-multiplier alternant codes, proves a three-block cubic gradient rank formula and exhibits two configurations with equal individual quartic ranks but joint ranks 25 and 23.

## Verification sources

The `lean/` directory contains the formal results on squarefree coordinate tests, layer bounds, algebraic and counting steps, and the finite quartic matrices. The `verification/` directory contains the finite enumerators, certificates and tables. The probability estimates for the code ensembles use the arguments in the paper.

## License

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification sources are distributed under the [MIT License](LICENSE).
