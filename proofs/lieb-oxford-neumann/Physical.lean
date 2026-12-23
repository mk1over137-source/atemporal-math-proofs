module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import LawMarginal
public import Application
public import LO_C0_TextbookBridge
public import LO_T2_A_Closure

@[expose] public section

/-!
# Physical units, arbitrary probability laws and the Coulomb singularity

Use the closure theorem of Pálsson, arXiv:2612.12980v1, Theorem S17
(archive v1.1, LO_T2_A_Closure). Its input is a smooth raw-coordinate
inequality. The output uses physical Lebesgue volume and the sum of all
coordinate marginals. A second formulation uses nonnegative extended
integrals so that configurations on a collision diagonal have infinite cost.
-/
open MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.T2

noncomputable section
namespace Neumann.Endpoint

theorem physical_endpoint
    (hs : SmoothRawNBodyBound (9/10 - delta revisedFactor)) :
    LiebOxfordUpperBound (endpoint revisedFactor) := by
  rw [endpoint,scale_conversion,← div_eq_mul_inv]
  exact T2.A.closure hs

theorem physical_decimal
    (hs : SmoothRawNBodyBound (9/10 - delta revisedFactor)) :
    LiebOxfordUpperBound 1.450792758613765506 := by
  intro N ρ μ h
  have hp : 0 ≤ ∫ x, ρ x ^ (4/3:ℝ) :=
    integral_nonneg fun x => Real.rpow_nonneg (h.rho_nonneg x) _
  exact (mul_le_mul_of_nonneg_right (neg_le_neg endpoint_interval.2.le) hp).trans
    (physical_endpoint hs N ρ μ h)

/-- Strict upper bound for the infimum over all nonnegative admissible
physical coefficients. The endpoint itself is an admissible coefficient. -/
theorem physical_infimum
    (hs : SmoothRawNBodyBound (9/10 - delta revisedFactor)) :
    sInf {k : ℝ | 0 ≤ k ∧ LiebOxfordUpperBound k} < 1.450792758613765506 := by
  refine lt_of_le_of_lt (csInf_le ?_ ?_) endpoint_interval.2
  · exact ⟨0, fun k hk => hk.1⟩
  · exact ⟨by linarith only [endpoint_interval.1],physical_endpoint hs⟩

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The L¹ marginal alone suffices here. If the power integral diverges,
the right side is infinite. The same holds if the pair energy diverges. -/
theorem classical_of_physical {k : ℝ} (hk : 0 < k) (hlo : LiebOxfordUpperBound k)
    {N : ℕ} (μ : Measure (Fin N → V)) [IsProbabilityMeasure μ] (ρ : V → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, μ.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : V × V, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → V, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂μ) +
      ENNReal.ofReal k * ∫⁻ x : V, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) := by
  refine hartree_le_pair_add_local hk hρ h1 ?_
  intro h43
  have hMarg := marginalDensity_of_map_sum hρ h1 h43 hm
  exact liebOxford_ennreal_unconditional hlo hMarg

theorem classical_endpoint
    (hs : SmoothRawNBodyBound (9/10 - delta revisedFactor))
    {N : ℕ} (μ : Measure (Fin N → V)) [IsProbabilityMeasure μ] (ρ : V → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, μ.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : V × V, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → V, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂μ) +
      ENNReal.ofReal (endpoint revisedFactor) * ∫⁻ x : V, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) :=
  classical_of_physical (by linarith only [endpoint_interval.1]) (physical_endpoint hs) μ ρ hρ h1 hm

theorem classical_decimal
    (hs : SmoothRawNBodyBound (9/10 - delta revisedFactor))
    {N : ℕ} (μ : Measure (Fin N → V)) [IsProbabilityMeasure μ] (ρ : V → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, μ.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : V × V, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → V, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂μ) +
      ENNReal.ofReal 1.450792758613765506 * ∫⁻ x : V, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) :=
  classical_of_physical (by norm_num) (physical_decimal hs) μ ρ hρ h1 hm

end Neumann.Endpoint
