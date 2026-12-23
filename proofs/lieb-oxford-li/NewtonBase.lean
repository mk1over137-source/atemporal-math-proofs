module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import GreenBase
public import Slope

@[expose] public section

/-! Derivative of a smeared Newton potential and radial divergence. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Multiplier of the radial displacement in the smeared Newton field. -/
def newtCoef (h r : ℝ) : ℝ := -1 / ((max h r)^2 * r)

/-- Radial Newton field of a smeared charge with center `c` and radius `h`. -/
def newtField (h : ℝ) (c x : V₃) : V₃ := newtCoef h ‖x-c‖ • (x-c)

variable {h : ℝ} {x c : V₃}

theorem dist_gradient (hx : x ≠ c) :
    HasGradientAt (fun y => ‖y-c‖) (‖x-c‖⁻¹ • (x-c)) x := by
  have h : HasFDerivAt (fun y => y-c) (ContinuousLinearMap.id ℝ V₃) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have hp : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hh := h.norm_sq.sqrt (by dsimp; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hh using 1
  ext v
  simp
  field_simp

theorem newtProfile_deriv {r h : ℝ} (hh : 0 < h) (hr : 0 < r) (hr' : r ≠ h) :
    HasDerivAt (shellNewton h) (-1 / (max h r)^2) r := by
  rcases hr'.lt_or_gt with hl | hl
  · rw [max_eq_left hl.le]
    have hd : HasDerivAt (fun t => (2*h - t) / h^2) (-1 / h^2) r :=
      ((hasDerivAt_id' r).const_sub (2*h)).div_const (h^2)
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr, gt_mem_nhds hl] with t ht hu
    exact shellNewton_inside hh ht.le hu.le
  · rw [max_eq_right hl.le]
    have hd : HasDerivAt (fun t => 1 / t) (-1 / r^2) r := by
      convert (hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id' r) hr.ne' using 1
      simp
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hl] with t ht
    exact shellNewton_outside hh ht.le

theorem newtField_gradient (hh : 0 < h) (hx : x ≠ c) (hr : ‖x-c‖ ≠ h) :
    HasGradientAt (fun y => shellNewton h ‖y-c‖) (newtField h c x) x := by
  have hp : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hg := (newtProfile_deriv hh hp hr).comp_hasFDerivAt x (dist_gradient hx).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hg using 1 <;> try rfl
  ext v
  simp only [newtField, newtCoef, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul]
  ring

private theorem radial_div {f : ℝ → ℝ} {a : ℝ} (hx : x ≠ c)
    (hf : HasDerivAt f a ‖x-c‖) :
    DifferentiableAt ℝ (fun y => f ‖y-c‖ • (y-c)) x ∧
    fluxDiv (fun y => f ‖y-c‖ • (y-c)) x = 3*f ‖x-c‖ + a * ‖x-c‖ := by
  have hp : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd := hf.comp_hasFDerivAt x (dist_gradient hx).hasFDerivAt
  have h : HasFDerivAt (fun y => y-c) (ContinuousLinearMap.id ℝ V₃) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  refine ⟨hd.differentiableAt.smul h.differentiableAt, ?_⟩
  have he : fluxDiv (fun y => y-c) x = 3 := by
    unfold fluxDiv
    rw [h.fderiv]
    simp
  have hh : DifferentiableAt ℝ (fun y => f ‖y-c‖) x := hd.differentiableAt
  rw [fluxDiv_smul hh h.differentiableAt, he]
  change f ‖x-c‖ * 3 + fderiv ℝ (f ∘ fun y => ‖y-c‖) x (x-c) = _
  rw [hd.fderiv, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

theorem newtField_diff_div (hh : 0 < h) (hx : x ≠ c) (hr : ‖x-c‖ ≠ h) :
    DifferentiableAt ℝ (newtField h c) x ∧
    fluxDiv (newtField h c) x = if ‖x-c‖ < h then -(2 / (h^2 * ‖x-c‖)) else 0 := by
  have hp : 0 < ‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let r := ‖x-c‖
  have hr0 : 0 < r := hp
  rcases hr.lt_or_gt with hl | hl
  · have hd : HasDerivAt (newtCoef h) (1 / (h^2 * r^2)) r := by
      have hd' : HasDerivAt (fun t => -1 / (h^2*t)) (1 / (h^2*r^2)) r := by
        convert (hasDerivAt_const r (-1:ℝ)).div ((hasDerivAt_id' r).const_mul (h^2))
          (by dsimp; positivity) using 1
        field_simp
        ring
      apply hd'.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hl] with t ht
      simp only [newtCoef, max_eq_left ht.le]
    obtain ⟨h₁,h₂⟩ := radial_div hx hd
    refine ⟨h₁,h₂.trans ?_⟩
    rw [ite_eq_left hl, newtCoef, max_eq_left hl.le]
    dsimp [r]
    field_simp
    ring
  · have hd : HasDerivAt (newtCoef h) (3 / r^4) r := by
      have hd' : HasDerivAt (fun t => -1 / t^3) (3 / r^4) r := by
        convert (hasDerivAt_const r (-1:ℝ)).div ((hasDerivAt_id' r).pow 3)
          (by dsimp; positivity) using 1
        norm_num
        field_simp
      apply hd'.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hl] with t ht
      simp only [newtCoef, max_eq_right ht.le, pow_succ _ 2]
    obtain ⟨h₁,h₂⟩ := radial_div hx hd
    refine ⟨h₁,h₂.trans ?_⟩
    rw [ite_eq_right (not_lt.mpr hl.le), newtCoef, max_eq_right hl.le]
    dsimp [r]
    field_simp
    ring

end Neumann
