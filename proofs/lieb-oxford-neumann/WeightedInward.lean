-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothBase

@[expose] public section

/-! # Interior differentiation of the inward averages -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff Convolution

variable {D : Domain n} {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
  {k : Space n → ℝ} {r : ℝ}

private theorem translated_test (hk : ContDiff ℝ ∞ k) (ho : ∀ y, r ≤ ‖y‖ → k y = 0)
    {z : Space n} {B : ℝ} (hz : ‖z‖ + r < B) :
    let φ := fun y => k (z - y)
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball 0 B ∧
      ∀ y v : Space n, fderiv ℝ φ y v = -(fderiv ℝ k (z - y) v) := by
  have h : Function.support (fun y => k (z - y)) ⊆ closedBall z r := by
    intro y hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact le_of_not_gt fun he => hy (ho _ he.le)
  refine ⟨hk.comp (contDiff_const.sub contDiff_id),
    .of_support_subset_isCompact (isCompact_closedBall _ _) h,
    (closure_minimal h isClosed_closedBall).trans ?_, ?_⟩
  · intro y hy
    rw [mem_ball, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hy
    exact lt_of_le_of_lt (norm_le_norm_sub_add y z) (by linarith)
  · intro y v
    have h' := (hk.differentiable (by simp) (z - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub z)
    change fderiv ℝ (k ∘ fun w => z - w) y v = _
    rw [h'.fderiv]
    simp

private theorem smooth_grad (hi : Integrable u) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (z v : Space n) :
    fderiv ℝ (smooth k u) z v = ∫ y, fderiv ℝ k (z - y) v * u y := by
  let L := (ContinuousLinearMap.mul ℝ ℝ).flip
  have hd := hc.hasFDerivAt_convolution_right L hi.locallyIntegrable (hk.of_le (by simp)) z
  have he := (hc.fderiv ℝ).convolutionExists_right (L.precompR (Space n))
    hi.locallyIntegrable (hk.continuous_fderiv (by simp)) z
  change fderiv ℝ (u ⋆[L, volume] k) z v = _
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply he.integrable]
  rfl

private theorem smooth_field (hi : Integrable G) (hk : Continuous k) (hc : HasCompactSupport k)
    (z v : Space n) :
    smooth k G z v = ∫ y, k (z - y) * G y v := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := Space n →L[ℝ] ℝ)).flip
  have he := hc.convolutionExists_right L hi.locallyIntegrable hk z
  change (G ⋆[L, volume] k) z v = _
  rw [convolution_def, ContinuousLinearMap.integral_apply he.integrable]
  rfl

private theorem integral_test {E : Type} [NormedAddCommGroup E]
    (B : ℝ) (f : Space n → E) (w : Space n → E → ℝ) (hw : ∀ y, w y 0 = 0) :
    (∫ y, w y ((ball 0 B).indicator f y)) = ∫ y in ball 0 B, w y (f y) := by
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : y ∈ ball (0 : Space n) B <;> simp [hy, hw]

theorem integrable_ball_extension {E : Type} [NormedAddCommGroup E] {B : ℝ} {f : Space n → E}
    (hf : MemLp f 2 (volume.restrict (ball 0 B))) : Integrable ((ball 0 B).indicator f) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact IntegrableOn.integrable_indicator (hf.integrable (by norm_num)) measurableSet_ball

private theorem WeakH1.smooth_deriv (h : WeakH1 D u G)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (ho : ∀ y, r ≤ ‖y‖ → k y = 0)
    {z : Space n} (hz : ‖z‖ + r < D.B) :
    HasFDerivAt (smooth k ((ball 0 D.B).indicator u))
      (smooth k ((ball 0 D.B).indicator G) z) z := by
  have hi := integrable_ball_extension h.2.1
  have hj := integrable_ball_extension h.2.2.1
  obtain ⟨ht, hs, hb, hd⟩ := translated_test hk ho hz
  have ha := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ).flip
    hi.locallyIntegrable (hk.of_le (by simp)) z
  have he : fderiv ℝ (smooth k ((ball 0 D.B).indicator u)) z =
      smooth k ((ball 0 D.B).indicator G) z := by
    ext v
    rw [smooth_grad hi hk hc, smooth_field hj hk.continuous hc,
      integral_test D.B u (fun y a => fderiv ℝ k (z - y) v * a) (by simp),
      integral_test D.B G (fun y A => k (z - y) * A v) (by simp)]
    simpa only [hd, neg_mul, integral_neg, neg_neg] using (h.2.2.2 _ ht hs hb v).symm
  rw [← he]
  exact ha.differentiableAt.hasFDerivAt

/-- Differentiate only where the kernel stays in the ball, then apply the chain rule. -/
theorem WeakH1.inward (h : WeakH1 D u G) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (ho : ∀ y, r ≤ ‖y‖ → k y = 0) {c : ℝ}
    (hc0 : 0 < c) (hr : c * D.B + r < D.B) :
    let f := fun x => smooth k ((ball 0 D.B).indicator u) (c • x)
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ ∀ x ∈ ball (0 : Space n) D.B,
      fderiv ℝ f x = c • smooth k ((ball 0 D.B).indicator G) (c • x) := by
  constructor
  · have hu : HasCompactSupport ((ball 0 D.B).indicator u) :=
      .intro (isCompact_closedBall 0 D.B) fun x hx =>
        indicator_of_notMem (mt (@ball_subset_closedBall _ _ _ _ x) hx) _
    let L := (ContinuousLinearMap.mul ℝ ℝ).flip
    have hi := integrable_ball_extension h.2.1
    have hd := hc.contDiff_convolution_right L hi.locallyIntegrable hk
    exact ⟨hd.comp (c • ContinuousLinearMap.id ℝ (Space n)).contDiff,
      (hu.convolution L hc).comp_homeomorph (Homeomorph.smulOfNeZero c hc0.ne')⟩
  · intro x hx
    rw [mem_ball, dist_zero_right] at hx
    have hz : ‖c • x‖ + r < D.B := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact (add_lt_add_left (mul_lt_mul_of_pos_left hx hc0) r).trans hr
    have ha := (h.smooth_deriv hk hc ho hz).comp x ((hasFDerivAt_id x).const_smul c)
    refine ha.fderiv.trans ?_
    ext v
    simp

end Weighted
