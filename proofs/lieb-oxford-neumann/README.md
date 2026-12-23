# Sharp Dirichlet energy bounds on nested balls

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Paper on Hexagon](https://hexagonmath.org/2612.05614v1) · [Original software](https://doi.org/10.5281/zenodo.25503497) · [Statements](Challenge.lean) · [Proof](Solution.lean)

Let two concentric balls in three-dimensional Euclidean space have radii 0 < b < B. Among real functions that are 1-Lipschitz on the closed outer ball and differ by s at two points of the closed inner ball, which have the least Dirichlet energy? We integrate the squared norm of the derivative over the open outer ball and multiply by 3/(4π).

For every gap 0 < s ≤ 2b, the minimum is attained. Every minimizing pair consists of antipodal points of the inner sphere. Once the ordered poles and one value have been specified, the minimizing function on the outer ball is unique. An orthogonal motion and an additive constant describe every other minimizing triple. The endpoint s = 2b is included. Larger gaps are infeasible.

## The 18 compared results

[Challenge.lean](Challenge.lean) states the definitions and claims independently over Mathlib. [Solution.lean](Solution.lean) imports the proofs under the same names. The namespace is Neumann, with the probability-law result in Neumann.Endpoint. [The alignment table](formalization.yaml) lists the precise entry points.

| Paper | What the proof establishes | Source |
|---|---|---|
| Theorem 1 and Corollary 2 | For Lipschitz constant L and positive difference below 4L(B − b), an affine bound, its optimal coefficients and the optimized comparison | [Paper](Paper.lean) |
| Theorem 1 | Fourth-order coefficient of the greatest ratio of s³ to energy as s decreases to zero, and the loss in the optimized comparison | [FourthGap](FourthGap.lean) |
| Theorem 5 | Existence of the finite data, positivity and attainment, the feasible range, the limit over finite programs and two-sided errors | [FiniteProgram](FiniteProgram.lean), [FiniteGap](FiniteGap.lean), [FiniteRate](FiniteRate.lean), [FiniteAttain](FiniteAttain.lean) |
| Theorem 6 and Corollary 7 | Antipodal reduction and convergence with error bounds for a single program at each resolution | [HeatAntipodal](HeatAntipodal.lean) |
| Theorem 6 | Equality cases and symmetries of the minimizer | [RotationClassification](RotationClassification.lean) |
| Theorem 10 | Lieb–Oxford inequality with coefficient 1.450792758613765506 for probability laws with nonnegative integrable summed marginal density | [GlobalBound](GlobalBound.lean) |

The [shared definitions](NestedDefinitions.lean) specify the normalization, admissible functions and finite quadrature conditions. The finite-program claims quantify over rules satisfying explicit accuracy and coverage conditions. The existence proof supplies such rules. The antipodal reduction uses Gaussian comparison. The separate stress argument in [EulerRegular](EulerRegular.lean) retains regularity hypotheses. The decimal bound is an application of this method. Stronger numerical bounds exist.

## Building and checking

Use elan and Git with the included [Lean 4.37.1 toolchain](lean-toolchain) and [manifest](lake-manifest.json) pinning [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

```sh
lake exe cache get
lake build Solution Challenge
```

The 18 placeholder warnings in Challenge mark the questions to compare. No proof imports Challenge. For isolated comparison, start with a fresh source checkout on Linux with bubblewrap and run `lake comparator --config comparator.json`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [workflow](../../.github/workflows/palomar.yml) requests the Palomar preflight.

## Provenance

The question grew out of [Left to Solve proposal 294890](https://github.com/lefttosolve2/open-math-agents/pull/294890). The original Lean 4.33.1 archive has 362 proof modules. This port brings the definitions used by the comparison together, preserves the proof modules and adds the two comparison entry points. The shared material includes 103 modules from the [companion two-plate proof](https://doi.org/10.5281/zenodo.25502511), earlier work distributed with the [Li adaptation](https://doi.org/10.5281/zenodo.25466960) and 60 modules adapted from [Gunnar K. Pálsson’s v1.1 archive](https://github.com/scatterer/lieb-oxford-lean-archive/tree/c44dd4d51b3d2249c03f167463e917bb937f8d40).

OpenAI Codex assisted with searches, derivations, writing, formalization, the port and verification under Mohan Kolli’s direction. Claude and Gemini reviews informed the exposition and the classification. No independent human specialist review is claimed. The code is Apache 2.0. See the [license](../../LICENSE), [notice](NOTICE), [upstream notice](PALSSON-NOTICE) and [original checksums](PALSSON-ORIGINALS.txt). The paper is licensed separately.
