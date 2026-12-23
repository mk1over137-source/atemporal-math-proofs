-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedInward

@[expose] public section

/-! # Control of the chain rule factor in the recovery sequence -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ContDiff Convolution

variable {D : Domain n} {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
  {k : Space n → ℝ} {c B ε : ℝ}

private theorem scale_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : 0 < c) (h1 : c ≤ 1) (x y : E) :
    ‖c • x - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + (2 * (1 - c) ^ 2) * ‖y‖ ^ 2 := by
  have he : c • x - y = c • (x - y) - (1 - c) • y := by module
  rw [he]
  have hl := norm_sub_le (c • (x - y)) ((1 - c) • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (sub_nonneg.mpr h1)] at hl
  have hm := mul_le_of_le_one_left (norm_nonneg (x - y)) h1
  refine (pow_le_pow_left₀ (norm_nonneg _) (hl.trans (add_le_add_left hm _)) 2).trans ?_
  linarith only [sq_nonneg (‖x - y‖ - (1 - c) * ‖y‖)]

private theorem mem_smooth
    (h : MemLp G 2 (volume.restrict (ball 0 B)))
    (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k) (c : ℝ) :
    MemLp (fun x => smooth k ((ball 0 B).indicator G) (c • x)) 2
      (volume.restrict (ball 0 B)) := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := Space n →L[ℝ] ℝ)).flip
  have hd := hs.contDiff_convolution_right L (integrable_ball_extension h).locallyIntegrable hk
  have ha := hd.continuous.comp ((continuous_const (y := c)).smul continuous_id)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) B).exists_bound_of_continuousOn
    ha.continuousOn
  apply MemLp.of_bound ha.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

theorem inward_bound (h : MemLp G 2 (volume.restrict (ball 0 B)))
    (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k) (hc : 0 < c) (h1 : c ≤ 1)
    (hd : ∀ x ∈ ball (0 : Space n) B, fderiv ℝ u x =
      c • smooth k ((ball 0 B).indicator G) (c • x))
    (ht : 2 * (1 - c) ^ 2 * (∫ x in ball 0 B, ‖G x‖ ^ 2) < ε / 2)
    (he : (∫ x in ball 0 B, ‖smooth k ((ball 0 B).indicator G) (c • x) - G x‖ ^ 2) ≤ ε / 4) :
    (∫ x in ball 0 B, ‖fderiv ℝ u x - G x‖ ^ 2) ≤ ε := by
  have hi := ((mem_smooth h hk hs c).sub h).norm.integrable_sq.const_mul (2 : ℝ)
  have hj := h.norm.integrable_sq.const_mul (2 * (1 - c) ^ 2)
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) (hi.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, hd x hx]
    exact scale_le hc h1 _ _
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_const_mul]
    simp only [Pi.sub_apply]
    linarith

/-- Choose a single contraction and a smaller kernel radius for both fields. -/
theorem inward_parameters {δ η A : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ c r : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 - δ < c ∧ 1 - η < c ∧ 0 < r ∧ r ≤ δ ∧ r ≤ η ∧
      c * B + r < B ∧ 2 * (1 - c) ^ 2 * A < ε / 2 := by
  have hc : ContinuousAt (fun c : ℝ => 2 * (1 - c) ^ 2 * A) 1 := by fun_prop
  have ha : ∀ᶠ c : ℝ in 𝓝 1, 2 * (1 - c) ^ 2 * A < ε / 2 :=
    hc.eventually_lt continuousAt_const (by linarith)
  have hh : ∀ᶠ c : ℝ in 𝓝[<] 1,
      0 < c ∧ c < 1 ∧ 1 - δ < c ∧ 1 - η < c ∧ 2 * (1 - c) ^ 2 * A < ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show 0 < (1 : ℝ) by norm_num)),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show 1 - δ < 1 by linarith)),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show 1 - η < 1 by linarith))]
      with c hc1 he hc0 hu hv
    exact ⟨hc0, hc1, hu, hv, he⟩
  obtain ⟨c, hc0, hc1, hu, hv, he⟩ := hh.exists
  have hr : 0 < B - c * B := by nlinarith
  obtain ⟨r, h0, hl⟩ := exists_between (lt_min hδ (lt_min hη hr))
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hl
  obtain ⟨h3, h4⟩ := lt_min_iff.mp h2
  exact ⟨c, r, hc0, hc1.le, hu, hv, h0, h1.le, h3.le, by linarith, he⟩

end Weighted
