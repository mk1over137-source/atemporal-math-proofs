-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedHeat

@[expose] public section

/-! # Second moments of Gaussian increments

Adapted to arbitrary dimension from Mohan Kolli's Neumann companion
`HeatTrialLimitMoment`.
-/

noncomputable section

namespace Weighted

open Set Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace

variable {n : ℕ} {K : ℝ≥0} {t : ℝ} {x : Space n} {f : Space n → ℝ}

private theorem exp_sq_le (x : ℝ) : x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h := Real.self_le_sinh_iff.mpr (show (0:ℝ) ≤ |x|/2 by positivity)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sinh_eq,div_pow,sq_abs,div_pow,sub_sq] at hs
  have h1 : Real.exp (|x|/2) * Real.exp (-(|x|/2)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h2 : Real.exp (|x|/2)^2 = Real.exp |x| := by
    rw [sq,← Real.exp_add,add_halves]
  have h3 : Real.exp (-(|x|/2))^2 = Real.exp (-|x|) := by
    rw [sq,← Real.exp_add,← neg_add,add_halves]
  rw [h2,h3,mul_assoc 2,h1] at hs
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hs
    linarith only [hs]
  · rw [abs_of_nonpos hx,neg_neg] at hs
    linarith only [hs]

theorem heat_mgf (p : Space n) :
    Integrable (fun z : Space n => heatDensity n 1 ‖z‖ * Real.exp ⟪p,z⟫_ℝ) ∧
    (∫ z : Space n, heatDensity n 1 ‖z‖ * Real.exp ⟪p,z⟫_ℝ) = Real.exp (‖p‖^2) := by
  have he (z : Space n) : heatDensity n 1 ‖z‖ * Real.exp ⟪p,z⟫_ℝ =
      heatDensity n 1 ‖(-2:ℝ) • p + z‖ * Real.exp (‖p‖^2) := by
    unfold heatDensity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add,
      norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
    congr 2
    ring
  simp_rw [he]
  refine ⟨((heatDensity_integrable n one_pos).comp_add_left _).mul_const _, ?_⟩
  rw [integral_mul_const,integral_add_left_eq_self (fun z : Space n => heatDensity n 1 ‖z‖),
    heatDensity_mass n (by norm_num), one_mul]

/-- The Gaussian has a finite second moment in every finite dimension. -/
theorem heatDensity_second_int (n : ℕ) :
    Integrable (fun z : Space n => heatDensity n 1 ‖z‖ * ‖z‖^2) := by
  have hi : Integrable (fun z : Space n => Real.exp (-(1 / 8) * ‖z‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
    positivity
  let c := (Real.pi / (1 / (4 * 1))) ^ ((Module.finrank ℝ (Space n) : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  have hm := (heatDensity_integrable n one_pos).1.mul
    (continuous_norm.pow 2).aestronglyMeasurable
  refine ((hi.const_mul 8).div_const c).mono' hm ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (heatDensity_nonneg n one_pos _) (sq_nonneg _)),
    heatDensity, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  have hz : ‖z‖^2 ≤ 8 * Real.exp (‖z‖^2 / 8) := by
    linarith only [Real.add_one_le_exp (‖z‖^2 / 8)]
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem heat_moment_est (p : Space n) (t : ℝ) :
    t^2 * (∫ z : Space n, heatDensity n 1 ‖z‖ * ⟪p,z⟫_ℝ^2) ≤
      2 * (Real.exp (t^2*‖p‖^2)-1) := by
  let F := fun (w z : Space n) => heatDensity n 1 ‖z‖ * Real.exp ⟪w,z⟫_ℝ
  have h1 := (heat_mgf (t • p)).1
  have h2 := (heat_mgf (-(t • p))).1
  have h3 : Integrable (fun z : Space n => heatDensity n 1 ‖z‖ * 2) :=
    (heatDensity_integrable n (by norm_num : (0:ℝ)<1)).mul_const 2
  have h : (∫ z : Space n, t^2 * (heatDensity n 1 ‖z‖ * ⟪p,z⟫_ℝ^2)) ≤
      ∫ z : Space n, (F (t • p) z + F (-(t • p)) z - heatDensity n 1 ‖z‖ * 2) := by
    refine integral_mono_of_nonneg ?_ ((h1.add h2).sub h3) ?_
    · refine Eventually.of_forall fun z => ?_
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (heatDensity_nonneg n (by norm_num : (0:ℝ)<1) _) (sq_nonneg _))
    · refine Eventually.of_forall fun z => ?_
      simp only [F,inner_neg_left,real_inner_smul_left]
      linarith only [mul_le_mul_of_nonneg_left (exp_sq_le (t*⟪p,z⟫_ℝ))
        (heatDensity_nonneg n (by norm_num : (0:ℝ)<1) ‖z‖)]
  have h12 : Integrable (fun z => F (t • p) z + F (-(t • p)) z) := h1.add h2
  rw [integral_const_mul,integral_sub h12 h3] at h
  unfold F at h
  rw [integral_add h1 h2,integral_mul_const,
    (heat_mgf _).2,(heat_mgf _).2,heatDensity_mass n (by norm_num),norm_neg,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith only [h]

theorem heatDensity_linear_bound (A : Space n →L[ℝ] ℝ) :
    (∫ z : Space n, heatDensity n 1 ‖z‖ * (A z)^2) ≤ 2*‖A‖^2 := by
  let p := (InnerProductSpace.toDual ℝ (Space n)).symm A
  have he (z : Space n) : A z = ⟪p,z⟫_ℝ := by
    change A z = InnerProductSpace.toDual ℝ (Space n) p z
    rw [show InnerProductSpace.toDual ℝ (Space n) p = A from
      LinearIsometryEquiv.apply_symm_apply ..]
  have hp : ‖p‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ _
  simp_rw [he,← hp]
  have hd : HasDerivAt (fun a : ℝ => Real.exp (a*‖p‖^2)) (‖p‖^2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (‖p‖^2)).exp
  apply ge_of_tendsto (hd.tendsto_slope_zero_right.const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  have h := heat_moment_est p (Real.sqrt a)
  rw [Real.sq_sqrt ha'.le] at h
  simp only [smul_eq_mul,zero_add,zero_mul,Real.exp_zero]
  rw [mul_left_comm,inv_mul_eq_div,le_div_iff₀ ha',mul_comm _ a]
  exact h

end Weighted
