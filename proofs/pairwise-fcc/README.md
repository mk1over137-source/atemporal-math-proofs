# Pairwise FCC crystallization for localized radial interactions

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Hexagon](https://hexagonmath.org/2612.10236v1) · [Lean archive](https://doi.org/10.5281/zenodo.25714455) · [Article and software](https://atemporalresearch.org/pairwise-fcc)

[Challenge](Challenge.lean) gives the definitions and statements with imports only from Mathlib. [Solution](Solution.lean) applies the proved statements in this project. [Comparator](comparator.json) checks the same eight declarations in the two environments. The permitted axioms are propext, Classical.choice and Quot.sound. The only deliberate proof holes are in the separate Challenge.

## Mathematical scope

The FCC lattice is the set of integer triples with even coordinate sum, scaled to nearest-neighbour distance one. Pair energy counts each unordered pair once. A supporting quadratic controls a narrow attractive well at unit distance. There are additional assumptions on the core, second derivative, relative values at two specified shells and vanishing lattice stress. The exact class is the definition `Fcc.admissible`.

| Comparator theorem in PairwiseFCC | Content | Proof |
|---|---|---|
| crystallization | For fixed positive κ and sufficiently small widths the infimum excess above FCC bulk energy for N distinct sites lies between two positive multiples of N^(2/3). Both constants and the width threshold precede choice of interaction and N. Closed FCC balls approach the bulk energy per point. Every valid periodic configuration has energy per point at least this value. Equality holds exactly for rigid images of FCC. | [Fcc.mainProof](FccFull.lean) |
| coercivity | Atoms separated by more than 1−α pay for missing contacts, interior hexagonal sites weighted by √α, and squared contact strain. The geometric collar precedes the choice of κ. | [Fcc.coerciveProof](FccFull.lean) |
| smoothExample | For every fixed positive κ the class contains smooth potentials with exact attractive tail −dα/r⁸ for r ≥ 3 at every sufficiently small positive width α. | [Fcc.nonemptyProof](FccExample.lean) |
| widthBound | Admissibility at a positive width below one tenth implies α < 5.6 × 10⁻⁸. The theorem gives a necessary upper bound. The sufficient threshold remains existential. | [Fcc.necessaryWidth](FccNarrow.lean) |
| reconstruction | The first length variation of each lattice bond of length r > 1 is a weighted sum of unit-edge variations. A single equivariant family works for all velocities. Each supporting endpoint lies within √2 of the reference segment. Coefficients are uniformly bounded with absolute sum at most Cr. | [Fcc.reconstructionProof](FccPartition.lean) |
| massBound | Dilation gives a signed sum equal to r and an absolute sum at least r for every representation by unit bonds. | [Fcc.dilation](FccSliceProof.lean) |
| axialCosts | On a positive cubic axis the minimum absolute sum is 3r. Among representations with this mass the smallest maximum coefficient magnitude is √2/4. Both bounds are attained. | [Fcc.axialOptimal](FccAxialOptimal.lean) |
| deficientSites | Every nonempty separated cluster at sufficiently small width has at least (1−α)² N^(2/3)/4 sites with fewer than twelve contacts. The main energy proof only needs the weaker N^(2/3)/25. | [Fcc.surfaceProof](FccSurfaceGrid.lean) |

No shape or existence theorem for a finite minimizing cluster is asserted. The periodic statement uses arbitrary invertible period maps and nonempty finite motifs with distinct representatives. The interaction class modifies the Flatley–Theil well assumption and contains no triplet term. The P05 historical comparison, first P06 example and P41 common-refinement explanation are written arguments. The formal periodic claim directly covers all permitted presentations. The formal proof of the geometric inputs includes the kissing bound, the needed all-sites contact classification and rigidity on balls.

## Reproduction

Use Lean 4.37.1 and the committed Mathlib manifest. From the directory containing this README, compile the two independent targets.

```sh
LEAN_NUM_THREADS=1 lake build Challenge Solution
```

The eight intentional Challenge warnings are expected. The large spherical certificates can take several hours. Allow ample memory and temporary disk space. This command builds the targets. Palomar's hosted mechanical check additionally compares exports and verifies the proof with the independent kernel.

## Provenance and review

Mohan Kolli directed the research. OpenAI Codex developed the argument, wrote and adapted Lean proofs, drafted the paper and prepared this port. AI reviewers checked the paper and its correspondence to the formal statements. Anthropic Claude supplied a separate check, a numerical width restriction and references. Google Gemini assisted with presentation and credit files. No human review of the proof has been reported.

The [metadata](formalization.yaml) separates mathematical references from code adaptations. These include Goel's completion by layers and the counting idea in Exposed and Projection, the four-neighbours spherical estimates, Wrzos's implementation of Musin's method, and Conti's formalization with Armstrong and Kempe's Sobolev work. The free-space result for this class and the joint long-bond bounds are the contributions proposed here. There is no claim to first priority for pair-only crystallization, the surface exponent, equivariant reconstruction or the local four-neighbours problem.

The coordinate-exit count and three-projection bound in P38 follow Dave Goel's [Exposed.lean](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/88417dd9481d309e49e7894b95a5f721a6781aad/lean/Crystal/Proofs/Exposed.lean#L16-L69) and [Projection.lean](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/blob/88417dd9481d309e49e7894b95a5f721a6781aad/lean/Crystal/Proofs/Projection.lean#L20-L133). [FccDiscrete](FccDiscrete.lean) bounds the number of deficient sites below by N^(2/3)/25. The [separate proof](FccSurfaceGrid.lean) obtains (1−α)² N^(2/3)/4 using both exits. There is no assertion of optimality for the factor 1/4.

See [Provenance](PROVENANCE.md), the [license](LICENSE) and [third-party notices](NOTICE).
