# Antipodal placement minimizes the Dirichlet energy of two plates in a ball

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Hexagon 2612.05601v1](https://hexagonmath.org/2612.05601v1) · Lean 4.37.1 · Apache 2.0

Where should two plates go if we want to use the least possible energy to keep them at different values? They can move within a ball, but each center must stay within distance $b$ of the origin. The answer is to put their centers at the two ends of *any* diameter of the inner ball. These are all the optimal placements whenever the constraints are feasible.

## The problem

Work in $\mathbb R^n$ for $n\ge 1$. The outer ball has radius $B>b>0$. The plates have radii $\alpha,\beta\ge 0$ and centers $p,q$ in the closed inner ball. Intersect each plate with the closed outer ball. A radius of zero gives a single point. For a fixed $s>0$, prescribe $u=s$ and $u=0$ on the first and second plates respectively, leaving the rest of the outer boundary free. Require $u$ to be 1-Lipschitz on the closed outer ball.

Let $P(p,q)$ be the infimum of $\int_{|x|<B}\rho(x)|\nabla u(x)|^2\,dx$ over such functions, with an empty infimum equal to infinity. The weight is

$$
\rho(x)=\exp\left(-\frac12\sum_{i=1}^k a_i\max\{0,|x|-R_i\}^2\right),
\qquad a_i\ge0,\quad R_i\ge b.
$$

The empty sum gives constant weight one. A radius above $B$ contributes zero to the exponent on the domain.

A pair is feasible precisely when $|p-q|\ge\alpha+\beta+s$. Thus a feasible placement exists exactly when $\alpha+\beta+s\le 2b$. In that case, for every unit vector $e$ and all allowed centers,

$$
P(p,q)\ge P(be,-be),\qquad
P(p,q)=P(be,-be)\iff |p|=b\ \text{and}\ q=-p.
$$

The statement includes the limiting case $\alpha+\beta+s=2b$.

## Seven statements to compare

[Challenge.lean](Challenge.lean) gives the definitions and theorem statements with Mathlib as the only import. [Solution.lean](Solution.lean) contains the corresponding proofs. The names below are in the namespace `TwoPlates`. [comparator.json](comparator.json) selects all seven.

| Paper | Name | What it establishes |
| --- | --- | --- |
| Theorem 1 | [`obstacle_explicit`](WeightedCheck.lean) | Moving the centers of monotone radial obstacles to opposite rays and then outward cannot increase the Sobolev energy infimum. Finite values admit ordered Lipschitz representatives. Minimizers differ by a constant almost everywhere. |
| Corollary 6 | [`plate_comparison`](WeightedPlate.lean) | The two inequalities for plates, the feasibility threshold, and uniqueness of the minimizer on the closed ball at every feasible placement. |
| Corollary 7 | [`diameter_minimum`](WeightedPoint.lean) | For two point plates and $0<s\le 2b$, one function on any chosen diameter minimizes energy against all admissible centers and trials. |
| Section 6 | [`capacity_comparison`](WeightedCapacity.lean) | The non-strict comparison and finiteness for separated condensers with almost everywhere plate constraints and no Lipschitz bound. |
| Theorem 8 | [`plates_strict`](WeightedOutward.lean) | On opposite rays, outward motion of feasible centers that increases separation strictly decreases energy. |
| Theorem 9 | [`plate_strict_angular`](WeightedAntipodal.lean) | At equal center norms, every feasible pair that is not antipodal admits a strict improvement by reflection. |
| Theorem 9 | [`plate_minimum_iff`](WeightedAntipodal.lean) | Equality with the diameter minimum holds precisely at the ordered diameters. |

The plate problem uses a uniform Lipschitz bound. The obstacle problem minimizes over a Sobolev graph described by simultaneous $L^2$ approximation of the function and its derivative. [WeightedEquivalence.lean](WeightedEquivalence.lean) identifies this graph with the distributional formulation on the ball. For condenser capacity, [WeightedCapacityCompact.lean](WeightedCapacityCompact.lean) obtains strong convergence of graph approximants using the midpoint identity. The paper uses weak compactness. Strictness and equality of placements in this project concern the plate problem.

## Proof route

The [stationary iteration](WeightedDiscrete.lean) combines Gaussian averaging with radial projections. The [weak equation](WeightedNeumann.lean) and a [direct comparison](WeightedPenalized.lean) give two approaches to the penalized problem. The [obstacle theorem](WeightedTheorem.lean) and [distance profiles](WeightedPlate.lean) yield comparison for the plates. A [tilted test](WeightedTilt.lean) and a [dipole estimate](WeightedShellGreen.lean) force the centers outward. Folding across a hyperplane and ruling out a [change of branch](WeightedSwitch.lean) then force antipodal alignment. The [interval formula](WeightedInterval.lean) gives an explicit one-dimensional example.

## Reproduce locally

With Git and elan installed, run these commands from this project directory.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The seven deliberate statement placeholders in Challenge produce warnings. The proof modules never import Challenge. Comparator checks the two modules independently and allows only `propext`, `Quot.sound` and `Classical.choice`. Building with Lake alone does not perform that comparison.

## Origin and credit

This is a port of the [Lean 4.33.1 archive](https://doi.org/10.5281/zenodo.25502511). All 114 mathematical modules are here. The [nested-balls companion](https://hexagonmath.org/2612.05614v1) uses the plate classification and shares part of this development. These proofs stand alone.

The question grew out of [Left to Solve proposal 294890](https://github.com/lefttosolve2/open-math-agents/pull/294890). Mohan Kolli proposed treating the comparison separately and asked about strictness and all optimal placements. OpenAI Codex assisted with derivations and searches, drafted the paper, generated the proofs and verification scripts, and carried out this port. Claude suggested the capacity question in a review. Claude and Gemini informed the exposition. No human specialist review is claimed. See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and [LICENSE](../../LICENSE).
