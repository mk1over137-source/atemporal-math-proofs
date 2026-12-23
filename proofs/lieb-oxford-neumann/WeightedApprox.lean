-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothBase

@[expose] public section

/-! # Approximation by inward dilation and convolution on a ball

A continuous compactly supported approximant absorbs both translations and the
dilation uniformly on the ball. The squared residual is controlled by convolution
and the Jacobian of the dilation.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter ContinuousLinearMap
open scoped Convolution

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Space n → E} {k : Space n → ℝ} {B c η : ℝ}

/-- The tangent line to the square at the norm of the mean gives Jensen's bound. -/
private theorem smooth_sq_le (hn : ∀ z, 0 ≤ k z) (hm : (∫ z, k z) = 1)
    (z : Space n) (hj : Integrable (fun y => k (z - y) * ‖f y‖ ^ 2)) :
    ‖smooth k f z‖ ^ 2 ≤ smooth k (fun y => ‖f y‖ ^ 2) z := by
  let t := ‖smooth k f z‖
  have hi := (integrable_of_integral_eq_one hm).comp_sub_left z
  have ht : 0 ≤ t := norm_nonneg _
  have hb : 2 * t * t ≤
      ∫ y, k (z - y) * ‖f y‖ ^ 2 + k (z - y) * t ^ 2 := by
    refine (mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm (fun y => k (z - y) • f y))
      (by positivity : 0 ≤ 2 * t)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg _ (hj.add (hi.mul_const _))
    · filter_upwards with y
      rw [norm_smul, Real.norm_of_nonneg (hn _), Pi.add_apply]
      linarith only [mul_nonneg (hn (z - y)) (sq_nonneg (t - ‖f y‖))]
    · exact Eventually.of_forall fun y => mul_nonneg (by positivity) (norm_nonneg _)
  rw [integral_add hj (hi.mul_const _), integral_mul_const, integral_sub_left_eq_self,
    hm, one_mul] at hb
  change t ^ 2 ≤ ∫ y, k (z - y) * ‖f y‖ ^ 2
  linarith only [hb]

private theorem smooth_dist_sq_le (hk : Continuous k) (hs : HasCompactSupport k)
    (hn : ∀ z, 0 ≤ k z) (hm : (∫ z, k z) = 1)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hi : LocallyIntegrable (fun y => ‖f y - g y‖ ^ 2) volume) (z : Space n) :
    dist (smooth k f z) (smooth k g z) ^ 2 ≤ smooth k (fun y => ‖f y - g y‖ ^ 2) z := by
  have he : smooth k f z - smooth k g z = smooth k (fun y => f y - g y) z := by
    have h (u : Space n → E) (hu : LocallyIntegrable u volume) :
        Integrable (fun y => k (z - y) • u y) := by
      simpa only [flip_apply, lsmul_apply] using
        (hs.convolutionExists_right (lsmul ℝ ℝ (E := E)).flip hu hk z).integrable
    simp only [smooth, smul_sub, integral_sub (h f hf) (h g hg)]
  rw [dist_eq_norm, he]
  apply smooth_sq_le hn hm
  exact (hs.convolutionExists_right (lsmul ℝ ℝ (E := ℝ)).flip hi hk z).integrable

private theorem smooth_mass_bound {r : Space n → ℝ}
    (hr : Integrable r) (hnr : ∀ x, 0 ≤ r x)
    (hn : ∀ z, 0 ≤ k z) (hm : (∫ z, k z) = 1) (hc : 1 / 2 ≤ c) :
    Integrable (fun x => smooth k r (c • x)) ∧
    (∫ x in ball (0 : Space n) B, smooth k r (c • x)) ≤
      2 ^ Module.finrank ℝ (Space n) * ∫ y, r y := by
  have hc' : 0 < c := by linarith
  have hk := integrable_of_integral_eq_one hm
  let L := (lsmul ℝ ℝ (E := ℝ)).flip
  have hi : Integrable (fun x => smooth k r (c • x)) :=
    (hr.integrable_convolution L hk).comp_smul hc'.ne'
  have he : (∫ z, smooth k r z) = ∫ y, r y := by
    change (∫ z, (r ⋆[L, volume] k) z) = _
    rw [integral_convolution L hr hk, hm]
    exact one_smul ℝ _
  refine ⟨hi, (setIntegral_le_integral hi ?_).trans ?_⟩
  · exact Eventually.of_forall fun x =>
      integral_nonneg fun y => mul_nonneg (hn _) (hnr _)
  rw [Measure.integral_comp_smul_of_nonneg volume (smooth k r) c (hR := hc'.le),
    smul_eq_mul, he, ← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      ((inv_le_comm₀ hc' (by norm_num : (0 : ℝ) < 2)).mpr (by rwa [← one_div])) _)
    (integral_nonneg hnr)

/-- A single radius controls both errors for a uniformly continuous field. -/
private theorem inward_radius {T : Type*} [PseudoMetricSpace T] {u : Space n → T}
    (hB : 0 ≤ B) (hu : UniformContinuous u) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ c : ℝ, 1 - δ < c → c ≤ 1 →
      ∀ x ∈ ball (0 : Space n) B, ∀ y ∈ ball (c • x) δ, dist (u y) (u x) ≤ η := by
  obtain ⟨ρ, hρ, h⟩ := uniformContinuous_iff.mp hu η hη
  let d := min (1 / 2 : ℝ) (ρ / (B + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (B + 1) ≤ ρ :=
    (le_div_iff₀ (by positivity : 0 < B + 1)).mp (min_le_right _ _)
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  intro a ha ha' x hx y hy
  apply le_of_lt
  apply h
  apply (dist_triangle y (a • x) x).trans_lt
  have he : dist (a • x) x ≤ d * B := by
    rw [dist_comm, dist_eq_norm, ← one_smul ℝ x, smul_smul, mul_one, ← sub_smul,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    exact mul_le_mul (by linarith) (mem_ball_zero_iff.mp hx).le (norm_nonneg _) hd.le
  apply (add_lt_add_of_lt_of_le (mem_ball.mp hy) he).trans_le
  change d + d * B ≤ ρ
  linarith only [hd']

private theorem dist_sq_three {T : Type*} [SeminormedAddCommGroup T] (u v w x : T) :
    ‖u - v‖ ^ 2 ≤ 3 * (dist u w ^ 2 + ‖v - x‖ ^ 2 + dist w x ^ 2) := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle4_right u v w x) 2).trans ?_
  linarith only [sq_nonneg (dist u w - dist v x), sq_nonneg (dist u w - dist w x),
    sq_nonneg (dist v x - dist w x)]

private theorem inward_error (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (hr : Integrable (fun y => ‖f y - g y‖ ^ 2))
    (hk : Continuous k) (hs : HasCompactSupport k) (hn : ∀ z, 0 ≤ k z)
    (hm : (∫ z, k z) = 1) (hc : 1 / 2 ≤ c) (hη : 0 ≤ η)
    (h : ∀ x ∈ ball (0 : Space n) B, dist (smooth k g (c • x)) (g x) ≤ √η) :
    (∫ x in ball (0 : Space n) B, ‖smooth k f (c • x) - f x‖ ^ 2) ≤
      3 * ((2 ^ Module.finrank ℝ (Space n) + 1) * (∫ y, ‖f y - g y‖ ^ 2) +
        volume.real (ball (0 : Space n) B) * η) := by
  let r := fun y => ‖f y - g y‖ ^ 2
  let D := ball (0 : Space n) B
  let R := fun x => smooth k r (c • x)
  obtain ⟨hR, hle⟩ := smooth_mass_bound (B := B) hr (fun _ => sq_nonneg _) hn hm hc
  have hRi : IntegrableOn R D := hR.integrableOn
  have hri : IntegrableOn r D := hr.integrableOn
  have hηi : IntegrableOn (fun _ => η) D :=
    integrableOn_const measure_ball_lt_top.ne
  have hb : (∫ x in D, ‖smooth k f (c • x) - f x‖ ^ 2) ≤
      ∫ x in D, 3 * (R x + r x + η) := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((hRi.add hri).add hηi).const_mul 3)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    refine (dist_sq_three _ _ (smooth k g (c • x)) (g x)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · exact add_le_add_left (smooth_dist_sq_le hk hs hn hm hf hg hr.locallyIntegrable (c • x)) _
    · exact (pow_le_pow_left₀ dist_nonneg (h x hx) 2).trans_eq (Real.sq_sqrt hη)
  refine hb.trans ?_
  rw [integral_const_mul, integral_add (f := fun x => R x + r x) (hRi.add hri) hηi,
    integral_add hRi hri, setIntegral_const, smul_eq_mul, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add hle (setIntegral_le_integral hr
      (Eventually.of_forall fun _ => sq_nonneg _))) _) (by norm_num)

/-- Uniform squared L² approximation on the ball for every sufficiently small
inward dilation and every normalized continuous kernel of sufficiently small support. -/
theorem inward_approx [FiniteDimensional ℝ E] {B : ℝ} (hB : 0 < B) {f : Space n → E}
    (hf : MemLp f 2 volume) (hi : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 1 - δ < c → c ≤ 1 → ∀ k : Space n → ℝ,
      Continuous k → (∀ z, 0 ≤ k z) → (∀ z, δ ≤ ‖z‖ → k z = 0) → (∫ z, k z) = 1 →
      (∫ x in ball (0 : Space n) B, ‖smooth k f (c • x) - f x‖ ^ 2) ≤ ε := by
  let := FiniteDimensional.completeSpace ℝ E
  let C := (2 : ℝ) ^ Module.finrank ℝ (Space n) + 1
  let V := volume.real (ball (0 : Space n) B)
  have hC : 0 < C := by unfold C; positivity
  have hV : 0 ≤ V := measureReal_nonneg
  let η := ε / (3 * (C + V))
  have hη : 0 < η := by unfold η; positivity
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  obtain ⟨g, hs, he, hg, hg'⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hη
  simp only [Real.rpow_two, ENNReal.ofReal_ofNat] at he hg'
  obtain ⟨δ, hδ, hδ', hd⟩ := inward_radius hB.le (hs.uniformContinuous_of_continuous hg)
    (Real.sqrt_pos.mpr hη)
  refine ⟨δ, hδ, ?_⟩
  intro c hc hc' k hk hn hk' hm
  have hsub : Function.support k ⊆ ball 0 δ := by
    intro y hy
    exact mem_ball_zero_iff.mpr (lt_of_not_ge fun hle => hy (hk' y hle))
  have hks := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
    (hsub.trans ball_subset_closedBall)
  have hr : Integrable (fun y => ‖f y - g y‖ ^ 2) := (hf.sub hg').norm.integrable_sq
  apply (inward_error hi.locallyIntegrable hg.locallyIntegrable hr hk hks hn hm
    (by linarith : 1 / 2 ≤ c) hη.le (B := B) ?_).trans
  · calc
      _ ≤ 3 * (C * η + V * η) := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left he hC.le) _) (by norm_num)
      _ = ε := by
        rw [← add_mul, ← mul_assoc]
        exact mul_div_cancel₀ ε (by positivity : 3 * (C + V) ≠ 0)
  · intro x hx
    have heq : smooth k g (c • x) = (k ⋆[lsmul ℝ ℝ, volume] g) (c • x) := by
      rw [convolution_eq_swap]
      rfl
    rw [heq]
    exact dist_convolution_le (Real.sqrt_nonneg η) hsub hn hm hg.aestronglyMeasurable
      (hd c hc hc' x hx)

end Weighted
