module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiPolySum
public import LiPolyCover
public import LiOuterCells
public import LiPolar
public import LiTailField
public import LiMultiplierPoint

@[expose] public section

/-! An unconditional three-dimensional Lieb–Oxford bound.
The normalized decrement 6095 / 10^10 uses the refinement in LiReduction. -/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "Sphere3" => Metric.sphere (0:R3) 1

/-- Sum the flag estimates over a polyhedral cover to prove the normalized volume bound `1/0.78`
under the three distance conditions. -/
theorem poly_volume : PolyVolume := by
  intro ι _ u b _ hc hb
  exact sum_flags hc hb (poly_cover hc (hb (mem_closedBall_self (by norm_num))))

/-- Establish the oscillation and tail estimates jointly within the screening reserve of a trial
density. -/
theorem analytic {h : R3 → ℝ} {c d : ℝ} (ht : TrialDensity h c d) :
    AnalyticInput h :=
  analytic_of_point ht (fun x _ _ ha hb => excess_point ht.positive x ha hb)

/-- Supply the density, packing and overlap estimates for every trial density. -/
theorem estimates : RequiredEstimates := by
  intro h c d ht
  exact ⟨density_of_continuum ht (analytic ht),packing_of_cells (cells_of_poly poly_volume) ht,
    overlap_unconditional ht⟩

/-- The physical Lieb–Oxford bound with Li's stated normalized decrement `6/10^7`. -/
theorem li_original :
    LiebOxfordUpperBound ((9/10 - 6/10^7)*((4*Real.pi/3)^(1/3:ℝ))) :=
  quoted_of_estimates estimates

/-- The physical coefficient with decrement `6095/10^10` is admissible. The infimum of all
admissible nonnegative coefficients is strictly less than `1.450791776106`. -/
theorem unconditional :
    LiebOxfordUpperBound ((9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ))) ∧
    sInf {k : ℝ | 0 ≤ k ∧ LiebOxfordUpperBound k} < 1.450791776106 := by
  refine ⟨?_,strict_of_estimates estimates⟩
  convert physical_of_estimates estimates (d:=gain) le_rfl using 1
  norm_num [coeff,gain,Neumann.Endpoint.conversion]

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
  refine (classical_of_estimates estimates law ρ hρ h1 hm).trans ?_
  exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal decimals.1.le) _)

end YongLi
