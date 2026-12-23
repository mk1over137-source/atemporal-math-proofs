module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerBase

@[expose] public section

/-!
# Positivity and local regularity of the rate

The charge weights are nonnegative on the unit interval. The moment formulas imply continuity
away from both endpoints of the charge range.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Cubing the real cube root recovers any nonnegative charge. -/
theorem root_cube (hs : 0 ≤ s) : (s^(1/3:ℝ))^3 = s :=
  LiebOxford.Blueprint.OneSided.C.rpow_third_cube hs

/-- Both endpoint weights and their convex combination are nonnegative on the unit interval. -/
theorem layer_pos {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ A z ∧ 0 ≤ C z ∧ 0 ≤ weight z := by
  have h0 := sub_nonneg.mpr hz'
  have h1 := sub_nonneg.mpr (pow_le_one₀ hz hz' (n:=2))
  have h2 : F z = z*(1+(1-z^2)/2) := by unfold F; ring
  have h3 : 1-F z = (1-z)^2*(z+2)/2 := by unfold F; ring
  have h4 : M z = z^4*(7/8+(1-z^2)/4) := by unfold M; ring
  have h5 : 1/8-z^3+M z = (1-z)^3*(1+3*z+6*z^2+2*z^3)/8 := by unfold M; ring
  have hA : 0 ≤ A z := by rw [A,h2,h5]; positivity
  have hC : 0 ≤ C z := by rw [C,h3,h4]; positivity
  exact ⟨hA,hC,by unfold weight; positivity⟩

/-- The covariance rate is nonnegative at each interior unit charge. -/
theorem rate_nonneg (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ rate h s := by
  obtain ⟨hA,_,hw⟩ := layer_pos (Real.rpow_nonneg hs.1.le (1/3:ℝ))
    (Real.rpow_le_one hs.1.le hs.2.le (by norm_num))
  obtain ⟨hU,hE,_⟩ := moment_nonneg hh (show s ∈ Ioo 0 (raw.mass h) from ⟨hs.1,hs.2.trans_le hm⟩)
  unfold rate
  positivity

/-- Continuity of the moment involving the third derivative at an interior charge. -/
theorem E_cont (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    ContinuousAt (E h) s := by
  have hd := (density_continuous hh).continuousAt (isOpen_Ioo.mem_nhds hs)
  have hp := hs.1
  have hi : ContinuousAt (fun x : ℝ => density h x / (4/3*x^(-(5/3):ℝ))) s :=
    hd.div (by fun_prop (disch := first | positivity | exact Or.inl hp.ne')) (by positivity)
  refine hi.congr ?_
  filter_upwards [Ioi_mem_nhds hp] with x hx
  have hx' : 0 < x := hx
  exact mul_div_cancel_left₀ _ (show (4:ℝ)/3*x^(-(5/3):ℝ) ≠ 0 by positivity)

/-- The covariance rate is continuous on the open charge interval below the total mass. -/
theorem rate_continuous (hh : PositiveDensity h cap decay) :
    ContinuousOn (rate h) (Ioo 0 (raw.mass h)) := by
  intro x hx
  have h1 := (U_deriv hh hx).continuousAt
  have h2 := E_cont hh hx
  apply ContinuousAt.continuousWithinAt
  unfold rate weight A C F M
  fun_prop (disch := norm_num)

/-- Integrate the rate on an interval bounded away from zero and total mass. -/
theorem rate_int (hh : PositiveDensity h cap decay) (hs : 0 < s) (ht : t < raw.mass h) :
    IntegrableOn (rate h) (Ioc s t) :=
  ((rate_continuous hh).mono (show Icc s t ⊆ Ioo 0 (raw.mass h) from
    fun _ hu => ⟨hs.trans_le hu.1,hu.2.trans_lt ht⟩)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end LiVariance
