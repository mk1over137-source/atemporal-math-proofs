-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedSmoothTrial

@[expose] public section

/-! # Weak limits of shrinking increments

The translation and compact domination arguments adapt Mathlib's
`Analysis.Calculus.Rademacher` to moving Lipschitz functions. Smooth tests
are dense in L¹ and the increment bounds are uniform in the step size.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ContDiff

variable {n : ℕ} {K J : ℝ≥0} {a : ℕ → ℝ} {f : ℕ → Space n → ℝ}
  {u w φ : Space n → ℝ}

/-- The Lipschitz bound survives taking a quotient in the direction variable. -/
theorem increment_lip (hu : LipschitzWith K u) (x : Space n) (t : ℝ) :
    LipschitzWith K (fun v => (u (x + t • v) - u x) / t) := by
  apply LipschitzWith.of_dist_le_mul
  intro v z
  by_cases ht : t = 0
  · simp [ht, mul_nonneg, dist_nonneg]
  rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr ht), ← dist_eq_norm]
  refine (hu.dist_le_mul _ _).trans_eq ?_
  rw [dist_add_left, dist_smul₀]
  ring

/-- Increment bound, including the totalized zero step. -/
theorem increment_bound (hu : LipschitzWith K u) (x v : Space n) (t : ℝ) :
    ‖(u (x + t • v) - u x) / t‖ ≤ (K : ℝ) * ‖v‖ := by
  simpa using (increment_lip hu x t).norm_sub_le v 0

/-- An arbitrary L¹ test can be replaced by a compactly supported Lipschitz test. -/
private theorem approximate_test (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Space n → ℝ) (J : ℝ≥0), LipschitzWith J φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖w x - φ x‖) ≤ ε := by
  obtain ⟨g, hc, he, hg, hi⟩ := hw.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let s := tsupport g
  let δ := (ε / 2) / (volume.real s + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ψ, hψ, hdist, hs⟩ :=
    hg.exists_contDiff_approx ⊤ continuous_const (fun _ => hδ)
  have hψc := hc.mono hs
  obtain ⟨J, hJ⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  refine ⟨ψ, J, hJ, hψc, ?_⟩
  have hm : MeasurableSet s := hc.isCompact.measurableSet
  have hb : Integrable (s.indicator (fun _ => δ)) volume :=
    (integrableOn_const hc.isCompact.measure_lt_top.ne).integrable_indicator hm
  have hp : (∫ x, ‖w x - ψ x‖) ≤ ∫ x, ‖w x - g x‖ + s.indicator (fun _ => δ) x := by
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (((hw.sub hi).norm).add hb) ?_
    filter_upwards with x
    simp only [← dist_eq_norm]
    refine (dist_triangle _ (g x) _).trans (add_le_add le_rfl ?_)
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, dist_comm]
      exact (hdist x).le
    have hg0 := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from hx)
    have hψ0 := Function.notMem_support.mp (mt (@hs x) (Function.notMem_support.mpr hg0))
    simp [hg0, hψ0, hx]
  rw [integral_add (f := fun x => ‖w x - g x‖) (hw.sub hi).norm hb,
    integral_indicator hm, setIntegral_const, smul_eq_mul] at hp
  have hδ' : δ * (volume.real s + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  linarith only [hp, hδ', hδ, he]

/-- Translation moves the quotient onto the test, reversing the direction. -/
private theorem transfer_increment (hu : Continuous u) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (v : Space n) (t : ℝ) :
    (∫ x, φ x * ((u (x + t • v) - u x) / t)) =
      ∫ x, ((φ (x + t • (-v)) - φ x) / t) * u x := by
  have h : (∫ x, φ x * u (x + t • v)) = ∫ x, φ (x + t • (-v)) * u x := by
    rw [← integral_add_right_eq_self _ (t • (-v))]
    simp
  have hi := (hφ.mul hu).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hi' := (hφ.mul (hu.comp (continuous_add_const (t • v)))).integrable_of_hasCompactSupport
    (μ := volume) hc.mul_right
  have hi'' := ((hφ.comp (continuous_add_const (t • (-v)))).mul hu).integrable_of_hasCompactSupport
    (μ := volume) (hc.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_right
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, mul_sub, sub_mul]
  rw [integral_div, integral_div, integral_sub, integral_sub, h] <;> assumption

/-- For small positive steps, a translated quotient vanishes off a fixed compact set. -/
theorem increment_off {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (v x : Space n) (hx : x ∉ cthickening ‖v‖ (tsupport φ)) :
    φ (x + t • v) - φ x = 0 := by
  have h0 : x ∉ tsupport φ := fun h => hx (self_subset_cthickening _ h)
  have h1 : x + t • v ∉ tsupport φ := by
    intro h
    apply hx
    apply mem_cthickening_of_dist_le _ _ _ _ h
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h0, sub_zero]

/-- With a compact test the transferred quotients admit a common integrable bound. -/
private theorem compact_increment_limit (hf : ∀ j, LipschitzWith K (f j))
    (hu : LipschitzWith K u) (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ)
    (v : Space n) :
    Tendsto (fun j => ∫ x, φ x * ((f j (x + a j • v) - f j x) / a j)) atTop
      (𝓝 (∫ x, φ x * fderiv ℝ u x v)) := by
  have he : (∫ x, φ x * fderiv ℝ u x v) = ∫ x, lineDeriv ℝ φ x (-v) * u x := by
    rw [← hu.integral_lineDeriv_mul_eq hφ hc]
    apply integral_congr_ae
    filter_upwards [hu.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv, mul_comm]
  simp_rw [he, fun j => transfer_increment (hf j).continuous hφ.continuous hc v (a j)]
  obtain ⟨C, hC⟩ := (ht 0).norm.isBoundedUnder_le.eventually_le
  let s := cthickening ‖-v‖ (tsupport φ)
  have hs : IsCompact s := hc.isCompact.cthickening
  let B := fun x : Space n => (J : ℝ) * ‖-v‖ * (K * ‖x‖ + C)
  refine tendsto_integral_filter_of_dominated_convergence (s.indicator B) ?_ ?_ ?_ ?_
  · filter_upwards with j
    have hj := (hf j).continuous
    have h := hφ.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ha.eventually (Ioc_mem_nhdsGT zero_lt_one), hC] with j hj h0
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_mul]
      refine mul_le_mul (increment_bound hφ x (-v) (a j)) ?_ (norm_nonneg _) (by positivity)
      have hd := (hf j).norm_sub_le x 0
      rw [sub_zero] at hd
      exact (norm_le_norm_sub_add (f j x) (f j 0)).trans (add_le_add hd h0)
    · rw [indicator_of_notMem hx, increment_off (φ := φ) hj (-v) x hx]
      simp
  · rw [integrable_indicator_iff hs.measurableSet]
    exact ContinuousOn.integrableOn_compact hs (by unfold B; fun_prop)
  · filter_upwards [hφ.ae_lineDifferentiableAt (-v)] with x hx
    have h := (hx.hasLineDerivAt.tendsto_slope_zero_right.comp ha).mul (ht x)
    simpa only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul] using h

/-- Convergence passes through simultaneous uniform approximation of both pairings. -/
theorem pairing_limit_of_approximation {X : ℕ → ℝ} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : ℕ → ℝ) (y : ℝ), Tendsto Y atTop (𝓝 y) ∧
      (∀ j, dist (X j) (Y j) ≤ ε) ∧ dist x y ≤ ε) : Tendsto X atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y, y, hy, hX, hx⟩ := h (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hy (ε / 3) (by positivity)] with j hj
  linarith only [dist_triangle4_right (X j) x (Y j) y, hX j, hx, hj]

/-- A uniform bound on the integrand controls the effect of changing the L¹ test. -/
private theorem change_test {F : Space n → ℝ} {C : ℝ}
    (hw : Integrable w) (hφ : Integrable φ) (hF : Measurable F) (hb : ∀ x, ‖F x‖ ≤ C) :
    dist (∫ x, w x * F x) (∫ x, φ x * F x) ≤ (∫ x, ‖w x - φ x‖) * C := by
  rw [dist_eq_norm, ← integral_sub (hw.mul_bdd hF.aestronglyMeasurable (.of_forall hb))
    (hφ.mul_bdd hF.aestronglyMeasurable (.of_forall hb)), ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hw.sub hφ).norm.mul_const C)
  filter_upwards with x
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

/-- Weak convergence of forward quotients with moving functions and vanishing steps. -/
theorem fixed_increment_limit (hf : ∀ j, LipschitzWith K (f j))
    (hu : LipschitzWith K u) (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hw : Integrable w) (v : Space n) :
    Tendsto (fun j => ∫ x, w x * ((f j (x + a j • v) - f j x) / a j)) atTop
      (𝓝 (∫ x, w x * fderiv ℝ u x v)) := by
  apply pairing_limit_of_approximation
  intro ε hε
  let C := (K : ℝ) * ‖v‖
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨ψ, L, hψ, hc, he⟩ := approximate_test hw (show 0 < ε / (C + 1) by positivity)
  have hi := hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hb : (∫ x, ‖w x - ψ x‖) * C ≤ ε := by
    refine (mul_le_mul_of_nonneg_right he hC).trans ?_
    exact (mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1)
      (by positivity : 0 ≤ ε / (C + 1))).trans_eq (div_mul_cancel₀ ε (by positivity))
  refine ⟨_, _, compact_increment_limit hf hu ht ha hψ hc v, ?_, ?_⟩
  · intro j
    have hj := (hf j).continuous.measurable
    exact (change_test hw hi (by fun_prop) (fun x => increment_bound (hf j) x v (a j))).trans hb
  · have hm : Measurable (fun x => fderiv ℝ u x v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ u)
    exact (change_test hw hi hm (fun x =>
      (fderiv ℝ u x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu) v)).trans hb

end Weighted
