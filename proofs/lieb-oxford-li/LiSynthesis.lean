module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiAngular
public import LiTail
public import LiWinnerIntegral
public import LiWeights

@[expose] public section

/-! The final interface. These are conditional theorems.
The inputs concern regular densities and finite sets of points only.
The closure to arbitrary laws is imported from the verified baseline. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

open Neumann.YongLi.Overlap

/-- Deduce the site overlap estimate from the cap data by comparing the Voronoi loss to the full
overlap loss. -/
theorem overlap_of_angular (ht : TrialDensity h cap decay) (ha : AngularInput h) :
    Overlap h := by
  intro n X hx i
  obtain ⟨hr,he⟩ := clipped_distance ht.positive hx i
  have hs : 0 < scale h (X i) := inv_pos.mpr (weight_pos ht.positive _)
  have hv : 0 ≤ voronoiLoss h X i :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hl := mul_nonneg hs.le hv
  have hcap := polar_result (rescaledSite ht.positive (X i)) hr
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (uncapped_nonneg _ _) hl
  have hm : margin (radiusRatio h X i) (positiveAmp h (X i))
      (Real.sqrt (Pdir (-1) (5/2) h (X i))) (uncapped h (X i)) = b h X i - debit h (X i) := by
    rw [margin, he, Neumann.YongLi.Overlap.loss, Real.sq_sqrt (pdir_nn _ _ _ _)]
    rfl
  rw [hm] at hcap
  exact (hcap (ha X hx i)).trans (mul_le_mul_of_nonneg_left (voronoi_loss_le_L ht hx i) hs.le)

/-- The remaining estimates, in continuum variables. -/
def Remaining : Prop :=
  GeometricCells ∧ ∀ (h : R3 → ℝ) (cap decay : ℝ), TrialDensity h cap decay →
    AnalyticInput h ∧ AngularInput h

/-- Derive the three estimates needed for closure from the geometric, analytic and angular
hypotheses. -/
theorem assemble (hs : Remaining) : RequiredEstimates := by
  intro h c r ht
  obtain ⟨ha,hp⟩ := hs.2 h c r ht
  exact ⟨density_of_continuum ht ha,packing_of_cells hs.1 ht,overlap_of_angular ht hp⟩

/-- The continuum hypotheses imply the physical bound with Li's stated decrement. -/
theorem li_bound (hs : Remaining) :
    LiebOxfordUpperBound ((9/10 - 6/10^7)*((4*Real.pi/3)^(1/3:ℝ))) :=
  quoted_of_estimates (assemble hs)

/-- Under the continuum hypotheses, the refined coefficient is admissible and the infimum of
admissible nonnegative coefficients is strictly below `1.450791776106`. -/
theorem refined_bound (hs : Remaining) :
    LiebOxfordUpperBound ((9/10 - 6095/10^10)*((4*Real.pi/3)^(1/3:ℝ))) ∧
    sInf {k : ℝ | 0 ≤ k ∧ LiebOxfordUpperBound k} < 1.450791776106 := by
  refine ⟨?_,strict_of_estimates (assemble hs)⟩
  convert physical_of_estimates (assemble hs) (d:=gain) le_rfl using 1
  norm_num [coeff,gain,Neumann.Endpoint.conversion]

end YongLi
