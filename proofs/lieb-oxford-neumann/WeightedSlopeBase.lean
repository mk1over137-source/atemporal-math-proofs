-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedTiltBase

@[expose] public section

/-! # Differentiating the frozen squared hinge under the integral -/

noncomputable section
namespace Weighted

open Metric Set MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ} {s α β r t ε δ l : ℝ} {e p x : Space n} {D : Domain n}
  {P : Profiles} {u : Space n → ℝ}

private theorem hinge_deriv (y : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const y ((0 : ℝ) ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun z : ℝ => max z 0) := by fun_prop
    have hh := (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    rw [max_self] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul]
    rcases le_total z 0 with h | h
    · simp [max_eq_right h]
    rw [max_eq_left h, sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa only [one_mul, mul_one, sq, two_mul, Pi.mul_def] using
        (hasDerivAt_id' y).mul (hasDerivAt_id' y)
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

private theorem center_deriv (h : ‖x - r • e‖ ≠ 0) :
    HasDerivAt (fun a : ℝ => ‖x - a • e‖)
      (-(⟪x - r • e, e⟫_ℝ / ‖x - r • e‖)) r := by
  have hd := (((hasDerivAt_id' r).smul_const e).const_sub x).norm_sq
  have ha := hd.sqrt (pow_ne_zero 2 h)
  simpa only [Real.sqrt_sq (norm_nonneg _), one_smul, inner_neg_right,
    mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num), neg_div] using ha

private theorem integrand_lip (hu : P.Good u) (he : ‖e‖ = 1) (D : Domain n) (x : Space n) :
    LipschitzWith (Real.nnabs (D.w x * (2 * P.s * P.K))) (fun a : ℝ =>
      D.w x * max (P.L ‖x - a • e‖ - u x) 0 ^ 2) := by
  let H := fun a : ℝ => max (P.L ‖x - a • e‖ - u x) 0
  have hh : LipschitzWith P.K H := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_sub_right]
    apply (P.hL.dist_le_mul ..).trans
    apply mul_le_mul_of_nonneg_left _ P.K.coe_nonneg
    rw [Real.dist_eq]
    apply (abs_norm_sub_norm_le ..).trans
    rw [sub_sub_sub_cancel_left, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      ← Real.dist_eq, dist_comm]
  have hH (a : ℝ) : H a ≤ P.s := max_le
    ((sub_le_self _ (hu.2 x).1).trans (P.bL _).2) ((hu.2 x).1.trans (hu.2 x).2)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (D.w x * H a ^ 2) (D.w x * H b ^ 2) ≤ |D.w x * (2 * P.s * P.K)| * _
  rw [Real.dist_eq, ← mul_sub, abs_mul, sq_sub_sq, abs_mul, abs_mul]
  have h := hh.dist_le_mul a b
  rw [Real.dist_eq] at h
  have hp : 0 ≤ H a + H b := add_nonneg (le_max_right ..) (le_max_right ..)
  have hs := (hu.2 x).1.trans (hu.2 x).2
  rw [abs_of_nonneg hp, abs_of_nonneg (by positivity : 0 ≤ 2 * P.s * P.K)]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hH a, hH b] :
    H a + H b ≤ 2 * P.s) h (abs_nonneg _) (by positivity) |>.trans_eq (by ring)) (abs_nonneg _)

/-- Radial factor in the derivative of the lower hinge. It may be set to
one beyond the collar, where the multiplying violation is zero. -/
def tiltRate (α ε : ℝ) (p e x : Space n) : ℝ :=
  (if ‖x - p‖ < α then ε else 1) * (⟪x - p, e⟫_ℝ / ‖x - p‖)

private theorem tilt_hinge_deriv (hα : 0 ≤ α) (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hu : 0 ≤ u x) (h : ‖x - r • e‖ ≠ 0) (ha : ‖x - r • e‖ ≠ α) :
    let P := tiltProfiles α β ε hα hs hε
    HasDerivAt (fun b : ℝ => max (P.L ‖x - b • e‖ - u x) 0 ^ 2)
      (2 * max (P.L ‖x - r • e‖ - u x) 0 * tiltRate α ε (r • e) e x) r := by
  let P := tiltProfiles α β ε hα hs hε
  let a := fun b : ℝ => ‖x - b • e‖
  have hd := center_deriv h
  suffices ∃ g : ℝ → ℝ, HasDerivAt g (tiltRate α ε (r • e) e x) r ∧
      (fun b => max (P.L (a b) - u x) 0) =ᶠ[𝓝 r] (fun b => max (g b) 0) by
    obtain ⟨g, hg, he⟩ := this
    change HasDerivAt (fun b => max (P.L (a b) - u x) 0 ^ 2)
      (2 * max (P.L (a r) - u x) 0 * _) r
    rw [show max (P.L (a r) - u x) 0 = max (g r) 0 from he.eq_of_nhds]
    apply ((hinge_deriv _).comp r hg).congr_of_eventuallyEq
    exact he.mono fun _ h => congrArg (fun z : ℝ => z ^ 2) h
  rcases ha.lt_or_gt with h | h
  · refine ⟨fun b => s + ε * (α - a b) - u x, ?_, ?_⟩
    · simpa only [tiltRate, ite_eq_left h, neg_neg] using
        ((((hd.const_sub α).const_mul ε).const_add s).sub_const (u x))
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with b hb
    have hb' : a b ≤ α := le_of_lt hb
    have hb₀ : 0 ≤ a b := norm_nonneg _
    simp only [P, tiltProfiles, max_eq_left (sub_nonpos.mpr hb'), sub_zero, max_eq_right hs,
      max_eq_right hb₀, max_eq_right (sub_nonneg.mpr hb')]
  refine ⟨fun b => s - (a b - α) - u x, ?_, ?_⟩
  · simpa only [tiltRate, ite_eq_right h.not_gt, one_mul, neg_neg] using
      (((hd.sub_const α).const_sub s).sub_const (u x))
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with b hb
  have hb' : α ≤ a b := le_of_lt hb
  simp only [P, tiltProfiles, max_eq_right (sub_nonneg.mpr hb'), max_eq_right (hα.trans hb'),
    max_eq_left (sub_nonpos.mpr hb'), mul_zero, add_zero]
  rcases le_total 0 (s - (a b - α)) with h' | h'
  · rw [max_eq_right h']
  rw [max_eq_left h', max_eq_right (sub_nonpos.mpr hu),
    max_eq_right (sub_nonpos.mpr (h'.trans hu))]

/-- The derivative at fixed competitor follows from a common Lipschitz
majorant. No regularity of the minimizer as the center varies is used. -/
theorem tilt_loss_deriv (D : Domain n) (r : ℝ) (he : ‖e‖ = 1) (hα : 0 ≤ α)
    (hs : 0 ≤ s) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hu : (tiltProfiles α β ε hα hs hε).Good u) :
    let P := tiltProfiles α β ε hα hs hε
    let f := fun x => D.w x * max (P.L ‖x - r • e‖ - u x) 0 * tiltRate α ε (r • e) e x
    Integrable f ∧ HasDerivAt (fun a : ℝ => loss D.w P.L (a • e) u) (2 * ∫ x, f x) r := by
  let P := tiltProfiles α β ε hα hs hε
  let F := fun (a : ℝ) x => D.w x * max (P.L ‖x - a • e‖ - u x) 0 ^ 2
  let f := fun x => D.w x * max (P.L ‖x - r • e‖ - u x) 0 * tiltRate α ε (r • e) e x
  have hi (a : ℝ) : Integrable (F a) := loss_integrable D.int D.off P.hL.continuous
    hu.1.continuous _
  have hm : AEStronglyMeasurable (fun x => 2 * f x) := by
    have hl := P.hL.continuous
    have hc := hu.1.continuous
    have hr : Measurable (tiltRate α ε (r • e) e) := by
      unfold tiltRate
      exact (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        measurable_const measurable_const).mul (by fun_prop)
    exact ((D.int.1.mul (show Continuous (fun x => max (P.L ‖x - r • e‖ - u x) 0)
      by fun_prop).aestronglyMeasurable).mul hr.aestronglyMeasurable).const_mul 2
  have : Nontrivial (Space n) :=
    ⟨e, 0, fun h => by simp [h] at he⟩
  have hae (c : ℝ) : ∀ᵐ x : Space n, ‖x - r • e‖ ≠ c := by
    simp only [ae_iff, not_ne_iff, ← dist_eq_norm]
    exact Measure.addHaar_sphere volume _ _
  obtain ⟨hi', hd⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (x₀ := r) univ_mem (.of_forall fun a => (hi a).1) (hi r) hm
    (.of_forall fun x => (integrand_lip hu he D x).lipschitzOnWith)
    (D.int.mul_const (2 * P.s * P.K)) (by
      filter_upwards [hae 0, hae α] with x hx ha
      have h := (tilt_hinge_deriv (β := β) hα hs hε (hu.2 x).1 hx ha).const_mul (D.w x)
      simpa only [F, f, P, mul_comm, mul_left_comm, mul_assoc] using h)
  rw [integral_const_mul] at hd
  have h₂ : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
  exact ⟨(integrable_const_mul_iff h₂ f).mp hi', hd⟩

end Weighted
