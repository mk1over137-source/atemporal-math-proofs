# A Lean proof of Yong Li’s Lieb–Oxford bound and a numerical refinement

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Paper](https://hexagonmath.org/2612.05146v1) · [Original software](https://doi.org/10.5281/zenodo.25466960) · [Statement](Challenge.lean) · [Proof](Solution.lean)

## The result

Fix any number $N \ge 0$ of particles in three-dimensional Euclidean space. Write $P$ for their joint probability law. Assume the sum of the coordinate marginals has density $\rho$ with respect to ordinary Lebesgue measure, with $\rho$ nonnegative and integrable. The direct Coulomb energy of this density satisfies

$$
\frac12 \iint \frac{\rho(x)\rho(y)}{\lvert x-y\rvert}\,dx\,dy
\le
\mathbb E_P \sum_{i<j} \frac{1}{\lvert X_i-X_j\rvert}
+ C \int \rho^{4/3}\,dx .
$$

The expectation counts each unordered pair once. All three quantities are nonnegative extended integrals, so collisions may have infinite cost. The theorem permits infinite energies. It requires neither independence nor symmetry of the law.

Write $C(d)=(9/10-d)(4\pi/3)^{1/3}$ and $d_*=6095/10^{10}$. [Corollary 2 of the paper](https://hexagonmath.org/2612.05146v1) gives the three claims selected in [comparator.json](comparator.json).

| Lean theorem | Claim |
| --- | --- |
| [`YongLi.lieb_oxford_exact`](Solution.lean) | The law inequality holds with the exact coefficient $C(d_*)$. |
| [`YongLi.coefficient_comparison`](Solution.lean) | $C(d_*)$ is strictly below both $1.450791776106$ and $C(6/10^7)$. |
| [`YongLi.lieb_oxford`](LiUnconditional.lean) | The same law inequality holds with $C=1.450791776106$. |

The smaller coefficient also implies [Yong Li’s Theorem 1](https://hexagonmath.org/2612.02335v1) by nonnegativity of the density integral. The change from Li’s stated coefficient is about $1.53\times10^{-8}$. Li assumes $N\ge 1$ and a finite integral of $\rho^{4/3}$. The formulation here includes the degenerate cases already covered in Kolli’s paper. The optimal constant remains open. The separate conditional scalar calculation in Section 9 is outside this entry.

## Argument and sources

The [Left to Solve question](https://lefttosolve.com/physics/p/lieb-oxford-inequality-optimal-constant) prompted an [earlier proposal](https://github.com/lefttosolve2/open-math-agents/pull/294890) using a two-point Neumann potential. Comparing that bound to Li’s led to this formalization.

The proof follows [Yong Li’s preprint](https://hexagonmath.org/2612.02335v1), used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It controls the variance of a field indexed by charge, bounds local oscillations of the density and compares two families of cells. The Lean development changes the cutoff measures, uses a rational polynomial bound in the packing argument and applies tangents before taking expectations. Keeping the exact oscillation constant and changing one square-root tangent gives the smaller coefficient. Li’s averaged estimate also implies this numerical improvement.

The proof uses [Gunnar K. Pálsson’s screening and closure argument](https://arxiv.org/abs/2612.12980v1). The repository includes 60 modules adapted from [his Lean archive](https://github.com/scatterer/lieb-oxford-lean-archive/tree/c44dd4d51b3d2249c03f167463e917bb937f8d40). Four further modules adapt parts of his calculations. See [NOTICE](NOTICE) and [PALSSON-NOTICE](PALSSON-NOTICE).

[LiClosure.lean](LiClosure.lean) reduces the inequality to density, packing and overlap estimates on regular trial densities. [LiSynthesis.lean](LiSynthesis.lean) records an intermediate conditional result. [LiUnconditional.lean](LiUnconditional.lean) proves all three. The closure step removes intermediate regularity assumptions from the final law. [LiReduction.lean](LiReduction.lean) supplies the numerical comparisons.

## Build and verification

The repository ports the proof and its dependencies from [release 1.0.0](https://doi.org/10.5281/zenodo.25466960) on Lean 4.33.1. Its 247 imported modules include 121 from the Li development, 66 from the earlier Neumann project and 60 from Pálsson’s archive. It uses Lean **4.37.1** with [Mathlib `58f6e1a`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). With elan and Git installed, run

```sh
lake exe cache get
lake build Challenge Solution
```

[Challenge.lean](Challenge.lean) imports Mathlib and declares the three statements independently. Its three deliberate `sorry` stubs are for Comparator. [Solution.lean](Solution.lean) imports the complete proof without the Challenge. It names the original release’s exact endpoint test and extracts the strict comparisons. The rounded law is imported under its original name. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Authorship and licence

Mohan Kolli directed this work. OpenAI Codex compared sources, developed the adapted derivations, wrote the new Lean proofs and verification scripts, ported dependencies, performed computations and drafted the manuscript. Codex also prepared this port and the comparison files. No independent specialist has reviewed this port. The checks address the formal statements. They establish neither priority nor fidelity of every detail of the exposition.

The software carries the [Apache License 2.0](../../LICENSE). The accompanying paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The cited authors retain credit for their work. No endorsement is implied.
