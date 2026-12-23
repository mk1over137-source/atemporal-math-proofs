-- Credit: Mohan Kolli, https://orcid.org/0009-0008-0270-2045
-- After Yong Li and Gunnar K. Pálsson. See NOTICE.
module

public import Mathlib

/-!
# Yong Li's Lieb–Oxford bound and a numerical refinement

Section 1 of https://hexagonmath.org/2612.05146v1, adapting Yong Li's Theorem 1
at https://hexagonmath.org/2612.02335v1. The joint law of a fixed number of
particles has summed marginal density ρ. The left side is the direct Coulomb
energy. The first term on the right is the expected pair cost, with collisions
costing infinity. Both sides take values in the extended nonnegative reals.
No symmetry, independence or finite energy assumption is imposed.

The two inequalities use the exact coefficient and its decimal upper bound.
The scalar comparison records the strict improvement.
This independent specification contains statement stubs for Comparator.
The proofs live in Solution and LiUnconditional.
-/

@[expose] public section

/-- Three-dimensional Euclidean space with its standard norm and inner product. -/
abbrev LiebOxford.R3 := EuclideanSpace ℝ (Fin 3)

open MeasureTheory LiebOxford
open scoped ENNReal
namespace YongLi

/-- The law inequality with the exact coefficient from Corollary 2. -/
theorem lieb_oxford_exact {N : ℕ}
    (law : Measure (Fin N → R3)) [IsProbabilityMeasure law] (ρ : R3 → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → R3, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal ((9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ))) *
        ∫⁻ x : R3, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) := by
  sorry

/-- The exact coefficient improves on the rounded endpoint and Li's stated coefficient. -/
theorem coefficient_comparison :
    (9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ)) < 1.450791776106 ∧
    (9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ)) < (9/10 - 6/10^7)*((4*Real.pi/3)^(1/3:ℝ)) := by
  sorry

/-- For any fixed particle number and joint probability law whose summed marginals have
nonnegative integrable density `ρ`, the direct energy is bounded by the expected pair energy
plus `1.450791776106` times the integral of `ρ^(4/3)`. Both sides use extended nonnegative
reals and ordinary Lebesgue units. -/
theorem lieb_oxford {N : ℕ}
    (law : Measure (Fin N → R3)) [IsProbabilityMeasure law] (ρ : R3 → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → R3, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal 1.450791776106 * ∫⁻ x : R3, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) := by
  sorry

end YongLi
