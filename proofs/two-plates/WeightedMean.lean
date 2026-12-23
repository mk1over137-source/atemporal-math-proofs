-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Vanishing from a radial first-derivative inequality

We rescale to a fixed ball before differentiating. The exceptional set for
Rademacher's theorem may depend on the positive scale. -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology NNReal

variable {n : ℕ} {K : ℝ≥0} {g : Space n → ℝ} {c : Space n} {C r : ℝ}

private theorem dilate_ball (f : Space n → ℝ) (c : Space n) (hr : 0 < r) :
    (∫ y in ball (0 : Space n) 1, f (c + r • y)) =
      (r ^ Module.finrank ℝ (Space n))⁻¹ * ∫ x in ball c r, f x := by
  have h (y : Space n) : c + r • y ∈ ball c r ↔ y ∈ ball (0 : Space n) 1 := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le,
      mem_ball_zero_iff, mul_lt_iff_lt_one_right hr]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (fun x => (ball c r).indicator f x) c, ← smul_eq_mul,
    ← Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change _ = (ball c r).indicator f (c + r • y)
  by_cases hy : y ∈ ball (0 : Space n) 1
  · rw [indicator_of_mem hy, indicator_of_mem ((h y).mpr hy)]
  rw [indicator_of_notMem hy, indicator_of_notMem (mt (h y).mp hy)]

private theorem radial_lip (hg : LipschitzWith K g) (c : Space n) {y : Space n}
    (hy : y ∈ ball 0 1) : LipschitzWith K (fun t : ℝ => g (c + t • y)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  refine (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hy).le

private theorem radial_continuous (hg : Continuous g) (c : Space n) :
    Continuous (fun t : ℝ => ∫ y in ball (0 : Space n) 1, g (c + t • y)) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := volume.restrict (ball (0 : Space n) 1))
    (f := fun (t : ℝ) y => g (c + t • y)) (by unfold Function.uncurry; fun_prop)
    (isCompact_closedBall (0 : Space n) 1)
  simpa only [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_self_of_subset_right ball_subset_closedBall] using h

private theorem radial_deriv (hg : LipschitzWith K g) (c : Space n) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => ∫ y in ball (0 : Space n) 1, g (c + t • y))
      (∫ y in ball (0 : Space n) 1, fderiv ℝ g (c + r • y) y) r := by
  let F := fun (t : ℝ) (y : Space n) => g (c + t • y)
  have hF (t : ℝ) : Continuous (F t) := hg.continuous.comp (by fun_prop)
  have hm : Measurable (fun y : Space n => fderiv ℝ g (c + r • y) y) := by
    exact ContinuousLinearMap.measurable_apply₂.comp
      (((measurable_fderiv ℝ g).comp (show Measurable fun y => c + r • y by
        fun_prop)).prodMk measurable_id)
  have hi : IntegrableOn (F r) (ball 0 1) :=
    ((hF r).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) univ_mem
    (.of_forall fun t => (hF t).aestronglyMeasurable) hi hm.aestronglyMeasurable
    (bound := fun _ => (K : ℝ)) ?_ (integrableOn_const (by finiteness)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa only [Real.nnabs_of_nonneg K.coe_nonneg, Real.toNNReal_coe] using
      (radial_lip hg c hy).lipschitzOnWith
  have h := (measurePreserving_add_left volume c).quasiMeasurePreserving.ae
    (hg.ae_differentiableAt (μ := volume))
  filter_upwards [ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul volume hr.ne').ae h)]
    with y hy
  have hd : HasDerivAt (fun t : ℝ => c + t • y) y r := by
    simpa using ((hasDerivAt_id' r).smul_const y).const_add c
  exact hy.hasFDerivAt.comp_hasDerivAt r hd

private theorem radial_le (hr : 0 < r)
    (ha : (∫ x in ball c r, fderiv ℝ g x (x - c)) ≤ C * r * ∫ x in ball c r, g x) :
    (∫ y in ball (0 : Space n) 1, fderiv ℝ g (c + r • y) y) ≤
      C * ∫ y in ball (0 : Space n) 1, g (c + r • y) := by
  apply le_of_mul_le_mul_left _ hr
  have h := dilate_ball (fun x => fderiv ℝ g x (x - c)) c hr
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, integral_const_mul] at h
  rw [h, dilate_ball g c hr]
  exact (mul_le_mul_of_nonneg_left ha (by positivity :
    0 ≤ (r ^ Module.finrank ℝ (Space n))⁻¹)).trans_eq (by ring)

private theorem radial_ode {F dF : ℝ → ℝ} (hF : Continuous F) (h0 : F 0 = 0)
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt F (dF r) r)
    (ha : ∀ᶠ r in 𝓝[>] 0, dF r ≤ C * F r) :
    ∀ᶠ r in 𝓝[>] 0, F r ≤ 0 := by
  obtain ⟨R, hR, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  let u := fun x => Real.exp (-C * x) * F x
  have hu : AntitoneOn u (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
      (f' := fun x => Real.exp (-C * x) * (-C * 1) * F x + Real.exp (-C * x) * dF x)
      (by unfold u; fun_prop) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact ((((hasDerivAt_id' x).const_mul (-C)).exp).mul (hd x hx.1)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have h : dF x ≤ C * F x := hall hx
      linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-C * x)).le]
  filter_upwards [Ioo_mem_nhdsGT hR] with x hx
  have h := hu (left_mem_Icc.mpr (le_of_lt hR)) ⟨hx.1.le, hx.2.le⟩ hx.1.le
  simp only [u, h0, mul_zero] at h
  exact nonpos_of_mul_nonpos_right h (Real.exp_pos _)

private theorem radial_global (hg : LipschitzWith K g) (h0 : g c = 0)
    (hnn : ∀ᶠ x in 𝓝 c, 0 ≤ g x)
    (ha : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x in ball c r, fderiv ℝ g x (x - c)) ≤
      C * r * ∫ x in ball c r, g x) :
    ∀ᶠ x in 𝓝 c, g x = 0 := by
  have h := radial_ode (C := C) (radial_continuous hg.continuous c)
    (by simp [h0]) (fun _ hr => radial_deriv hg c hr) (by
      filter_upwards [self_mem_nhdsWithin, ha] with r hr ha'
      exact radial_le hr ha')
  obtain ⟨δ, hδ, hnn'⟩ := Metric.eventually_nhds_iff.mp hnn
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨r, ⟨hr, hr'⟩, hf⟩ := (hmem.and h).exists
  rw [dilate_ball g c hr] at hf
  have hle : (∫ x in ball c r, g x) ≤ 0 := by
    exact nonpos_of_mul_nonpos_right hf (by positivity)
  have hn : 0 ≤ᵐ[volume.restrict (ball c r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hnn' ((mem_ball.mp hx).trans hr')
  have hi : IntegrableOn g (ball c r) :=
    (hg.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hle (integral_nonneg_of_ae hn))
  have ht := Measure.eqOn_open_of_ae_eq he isOpen_ball hg.continuous.continuousOn
    continuous_zero.continuousOn
  filter_upwards [ball_mem_nhds c hr] with x hx
  exact ht hx

/-- A local strong minimum test from a one-sided integral inequality on
concentric balls. No second derivatives of the function are required. -/
theorem radial_minimum (hg : ∃ s ∈ 𝓝 c, LipschitzOnWith K g s) (h0 : g c = 0)
    (hnn : ∀ᶠ x in 𝓝 c, 0 ≤ g x)
    (ha : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x in ball c r, fderiv ℝ g x (x - c)) ≤
      C * r * ∫ x in ball c r, g x) :
    ∀ᶠ x in 𝓝 c, g x = 0 := by
  obtain ⟨s, hs, hgs⟩ := hg
  obtain ⟨f, hf, he⟩ := hgs.extend_real
  have he' : g =ᶠ[𝓝 c] f := by filter_upwards [hs] with x hx using he hx
  have hf0 : f c = 0 := (he (mem_of_mem_nhds hs)).symm.trans h0
  have hfn : ∀ᶠ x in 𝓝 c, 0 ≤ f x := by
    filter_upwards [hnn, he'] with x hx hx' using hx.trans_eq hx'
  have hfa : ∀ᶠ r : ℝ in 𝓝[>] 0, (∫ x in ball c r, fderiv ℝ f x (x - c)) ≤
      C * r * ∫ x in ball c r, f x := by
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp (he'.and (he'.fderiv (𝕜 := ℝ)))
    filter_upwards [ha, Ioo_mem_nhdsGT hδ] with r hr hr'
    have hw (x : Space n) (hx : x ∈ ball c r) := hh ((mem_ball.mp hx).trans hr'.2)
    rw [setIntegral_congr_fun measurableSet_ball
      (g := fun x => fderiv ℝ g x (x - c)) (fun x hx => by rw [← (hw x hx).2]),
      setIntegral_congr_fun measurableSet_ball (f := f) (g := g) (fun x hx => (hw x hx).1.symm)]
    exact hr
  filter_upwards [radial_global hf hf0 hfn hfa, he'] with x hx hx' using hx'.trans hx

end Weighted
