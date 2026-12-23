# Exact distance from the three-level GHZ state to the null cone

Lean proofs by [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) for the three-level part of [Exact Distance from Tripartite GHZ States to the Null Cone in Local Dimensions Three and Four](https://hexagonmath.org/2612.05987v1).

The null cone consists of complex tensors that can be driven arbitrarily close to zero by determinant-one changes of coordinates on each of their three factors. A tensor may use all 27 coordinates. How close can such a tensor come to the three-level GHZ state?

The squared distance is **1/6**. Among unit tensors in the null cone, the largest squared overlap with the GHZ state is **5/6**. Both optima are attained.

## Statements

[Challenge.lean](Challenge.lean) states the eight claims selected in [comparator.json](comparator.json). [Solution.lean](Solution.lean) supplies their proofs. Every name in the table has the prefix `GHZ.`.

| Name | Claim |
| --- | --- |
| `support_reduction` | A tensor belongs to the null cone exactly when, after one of the six permutations of its factors and unitary changes of basis, every entry with $i+j+\omega_k<4$ vanishes, where $\omega=(0,2,3)$ and indices begin at zero. |
| `nearest_mem` | Subtracting $1/4$ from each of the eight entries indexed by $\{0,1\}^3$ in the unnormalized diagonal $D_3=\sum_{i=0}^2 e_i^{\otimes 3}$ gives a tensor $R_3$ in the cone. |
| `nearest_error` | The squared Frobenius error of $R_3$ relative to $D_3$ is $1/2$. |
| `distance_exact` | The squared distance from $D_3$ to the entire cone is $1/2$, so $R_3$ is a nearest point. |
| `normalized_distance_exact` | The squared distance from $g_3=D_3/\sqrt 3$ to the entire cone is $1/6$. |
| `norm_ghz` | The Frobenius norm of $g_3$ is one. |
| `fidelity_upper` | Every unit vector $Y$ in the cone satisfies $\lvert\langle g_3,Y\rangle\rvert^2\le 5/6$. |
| `fidelity_attained` | A unit vector in the cone attains equality. |

The support equivalence is Lemma 2. The distances, nearest example and maximum squared overlap are the three-level claims of Theorem 1. The two distances have no hypotheses. The cone contains zero, and the competitor in each distance problem has no normalization constraint. Only the fidelity bound assumes a unit null competitor. The proof uses the Euclidean closure of the orbit and the ordinary complex inner product, linear in its second argument.

The paper also classifies all three-level nearest tensors, treats dimension four and derives a corollary for grouped tensor powers. Those results lie outside this Lean development. The [published supplement](https://doi.org/10.5281/zenodo.25527022) contains integer certificates for dimension four.

## Proof

1. [SupportDefs](GHZ/SupportDefs.lean) defines the action and the null cone. [SupportSVD](GHZ/SupportSVD.lean) and [SupportOrbit](GHZ/SupportOrbit.lean) extract three weight lists in limiting unitary bases from a contracting sequence. [SupportForward](GHZ/SupportForward.lean) derives the allowed support. The exceptional slice may vanish, a case handled by [SupportZero](GHZ/SupportZero.lean). [SupportReverse](GHZ/SupportReverse.lean) constructs contracting diagonal matrices for the converse.
2. [Ratios](GHZ/Ratios.lean) bounds the mass of the diagonal tensor outside the allowed support in every choice of local unitary bases. The decisive estimate combines [slice mass](GHZ/SliceMass.lean), the [complementary block](GHZ/BlockEstimate.lean), a [binary estimate](GHZ/BinarySupport.lean) and a [scalar inequality](GHZ/ScalarComparison.lean). Lean uses two-row unitary rotations for compression and sums the mass of discarded binary coordinates. The paper uses Gram–Schmidt and a determinant argument at these steps.
3. [SupportBound](GHZ/SupportBound.lean) passes to the metric infimum in complex Euclidean space. [SupportNormalized](GHZ/SupportNormalized.lean) treats scaling and overlap. [Sharp](GHZ/Sharp.lean) constructs the nearest example and proves attainment.

## Reproduce

With Git and [elan](https://github.com/leanprover/elan) installed, use the pinned Lean 4.37.1 toolchain and [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

```sh
lake exe cache get
lake build Solution
lake build Challenge
lake env leanchecker --verbose GHZ Solution
```

The Challenge imports only Mathlib. Its eight statement placeholders produce expected warnings. The Solution imports the proof modules independently and uses only `propext`, `Classical.choice` and `Quot.sound`. On Linux with bubblewrap, use `lake comparator` in a fresh checkout for the independent comparison of the two modules. The config selects every claim in the table.

## Provenance and credit

This repository ports the 36 Lean modules in the [original Lean 4.33.1 archive](https://doi.org/10.5281/zenodo.25527022). It preserves the theorem statements and adds the separate Challenge and Solution. No additional mathematical result or priority claim is made.

The paper explains the origin of the question in Section 12. Work on an arithmetic tensor question led to the metric problem. The source of the suggestion that the unnormalized distance might be the same in all dimensions remains unknown. The [metadata](formalization.yaml) identifies the background references and scope.

Mohan Kolli directed the investigation. OpenAI Codex generated the arguments and original proofs and prepared this port. Anthropic Claude edited the paper and prepared the original archive. No human specialist review of these proofs has been recorded.

The [Apache License 2.0](../../LICENSE) covers the software. See [NOTICE](NOTICE) for attribution. The preprint is distributed separately under CC BY 4.0.
