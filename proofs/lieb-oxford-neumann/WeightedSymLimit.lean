-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedCovariance
public import WeightedDriftBase
public import WeightedSymHeat

@[expose] public section

/-! # Weak limit of the symmetric heat operator

At fixed increment direction, the quotient of the test converges strongly
and the quotient of the moving data converges weakly. A bound using two
translates of the test support permits integration in the Gaussian direction.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped NNReal Topology

variable {n : ℕ} {K J : ℝ≥0} {a : ℕ → ℝ} {f : ℕ → Space n → ℝ}
  {u φ : Space n → ℝ}

/-- The derivative of a compactly supported Lipschitz test is integrable. -/
private theorem test_deriv_int (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) :
    Integrable (fderiv ℝ φ) := by
  have hi : Integrable ((tsupport φ).indicator (fun _ => (J : ℝ))) :=
    (integrableOn_const hc.isCompact.measure_lt_top.ne).integrable_indicator
      hc.isCompact.measurableSet
  apply hi.mono' (measurable_fderiv ℝ φ).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx, norm_zero]

/-- The second Gaussian moment dominates the limiting bilinear form. -/
private theorem differential_pair_int (hu : LipschitzWith K u) (hi : Integrable (fderiv ℝ φ)) :
    Integrable (fun p : Space n × Space n =>
      heatDensity n 1 ‖p.1‖ * (fderiv ℝ φ p.2 p.1 * fderiv ℝ u p.2 p.1))
        (volume.prod volume) := by
  have hm (g : Space n → ℝ) : Measurable (fun p : Space n × Space n => fderiv ℝ g p.2 p.1) := by
    have he : Continuous (fun q : (Space n →L[ℝ] ℝ) × Space n => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    exact he.measurable.comp (((measurable_fderiv ℝ g).comp measurable_snd).prodMk measurable_fst)
  have hd : Continuous (fun p : Space n × Space n => heatDensity n 1 ‖p.1‖) := by
    unfold heatDensity
    fun_prop
  refine ((heatDensity_second_int n).mul_prod (hi.norm.mul_const (K : ℝ))).mono'
    (hd.measurable.mul ((hm φ).mul (hm u))).aestronglyMeasurable ?_
  filter_upwards with p
  have hp := heatDensity_nonneg n one_pos ‖p.1‖
  have hb := (fderiv ℝ u p.2).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu) p.1
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ((fderiv ℝ φ p.2).le_opNorm p.1)
    hb (norm_nonneg _) (by positivity)) hp).trans_eq ?_
  ring

/-- Integrate out the increment direction using the Gaussian covariance. -/
private theorem differential_pair (hu : LipschitzWith K u) (hi : Integrable (fderiv ℝ φ)) :
    (∫ z : Space n, heatDensity n 1 ‖z‖ * ∫ x, fderiv ℝ φ x z * fderiv ℝ u x z) =
      2 * ∫ x, fderiv ℝ u x (gradient φ x) := by
  let F := fun z x : Space n => heatDensity n 1 ‖z‖ * (fderiv ℝ φ x z * fderiv ℝ u x z)
  have h : Integrable (Function.uncurry F) (volume.prod volume) := differential_pair_int hu hi
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  simp_rw [mul_comm (fderiv ℝ φ x _)]
  exact heat_covariance (fderiv ℝ u x) (fderiv ℝ φ x)

/-- At a fixed direction, Rademacher's theorem permits replacement of the
test quotient by its derivative against the bounded quotients of the data. -/
private theorem test_error (hf : ∀ j, LipschitzWith K (f j)) (ha : Tendsto a atTop (𝓝[>] 0))
    (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) (z : Space n) :
    Tendsto (fun j => ∫ x, (((φ (x + a j • z) - φ x) / a j) - fderiv ℝ φ x z) *
      ((f j (x + a j • z) - f j x) / a j)) atTop (𝓝 0) := by
  let s := cthickening ‖z‖ (tsupport φ)
  have hs : IsCompact s := hc.isCompact.cthickening
  let B := ((J : ℝ) * ‖z‖ + J * ‖z‖) * (K * ‖z‖)
  have hi : Integrable (s.indicator (fun _ => B)) :=
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet
  rw [← integral_zero (α := Space n) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards with j
    have h := hφ.continuous.measurable
    have hj := (hf j).continuous.measurable
    have hm : Measurable (fun x => fderiv ℝ φ x z) :=
      (ContinuousLinearMap.measurable_apply z).comp (measurable_fderiv ℝ φ)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ha.eventually (Ioc_mem_nhdsGT zero_lt_one)] with j hj
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, norm_mul]
      have hd := (fderiv ℝ φ x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hφ) z
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (increment_bound hφ x z _) hd))
        (increment_bound (hf j) x z _) (norm_nonneg _) (by positivity)
    · have h0 : x ∉ tsupport φ := fun h => hx (self_subset_cthickening _ h)
      rw [indicator_of_notMem hx, increment_off hj z x hx, fderiv_of_notMem_tsupport ℝ h0]
      simp
  · filter_upwards [hφ.ae_differentiableAt] with x hx
    have ht : Tendsto (fun j => (φ (x + a j • z) - φ x) / a j - fderiv ℝ φ x z)
        atTop (𝓝 0) := by
      simpa only [trialQuot, Function.comp_apply, smul_zero, sub_zero, sub_self] using
        ((trialQuot_limit hx 0 z).comp ha).sub_const (fderiv ℝ φ x z)
    refine ht.zero_mul_isBoundedUnder_le ⟨(K : ℝ) * ‖z‖, ?_⟩
    rw [eventually_map]
    exact .of_forall fun j => increment_bound (hf j) x z _

/-- Pairing of two spatial quotients at the same increment. -/
private def incrementPair (φ u : Space n → ℝ) (t : ℝ) (z : Space n) : ℝ :=
  ∫ x, ((φ (x + t • z) - φ x) / t) * ((u (x + t • z) - u x) / t)

/-- The limit in one direction follows from weak convergence against a fixed L¹ test. -/
private theorem incrementPair_limit (hf : ∀ j, LipschitzWith K (f j)) (hu : LipschitzWith K u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) (ha : Tendsto a atTop (𝓝[>] 0))
    (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) (z : Space n) :
    Tendsto (fun j => incrementPair φ (f j) (a j) z) atTop
      (𝓝 (∫ x, fderiv ℝ φ x z * fderiv ℝ u x z)) := by
  have hi : Integrable (fun x => fderiv ℝ φ x z) :=
    (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp (test_deriv_int hφ hc)
  have hl := (test_error hf ha hφ hc z).add (fixed_increment_limit hf hu ht ha hi z)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards with j
  have h := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hj := (hf j).continuous
  have hm : Continuous (fun x => (f j (x + a j • z) - f j x) / a j) := by fun_prop
  have hb := Eventually.of_forall (fun x => increment_bound (hf j) x z (a j))
    (f := ae volume)
  have hi' : Integrable (fun x => (φ (x + a j • z) - φ x) / a j - fderiv ℝ φ x z) :=
    (((h.comp_add_right (a j • z)).sub h).div_const (a j)).sub hi
  rw [← integral_add (hi'.mul_bdd hm.aestronglyMeasurable hb)
    (hi.mul_bdd hm.aestronglyMeasurable hb)]
  unfold incrementPair
  apply integral_congr_ae
  filter_upwards with x
  rw [← add_mul, sub_add_cancel]

/-- The bound uses just the volume of the support and its translate, even
when the increment direction is large. -/
private theorem incrementPair_bound (hu : LipschitzWith K u)
    (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) (t : ℝ) (z : Space n) :
    ‖incrementPair φ u t z‖ ≤ ‖z‖ ^ 2 * (2 * volume.real (tsupport φ) * J * K) := by
  let C := (J : ℝ) * ‖z‖ * (K * ‖z‖)
  let g := (tsupport φ).indicator (fun _ => C)
  have hC : 0 ≤ C := by unfold C; positivity
  have hg : Integrable g := (integrableOn_const hc.isCompact.measure_lt_top.ne).integrable_indicator
    hc.isCompact.measurableSet
  have hp (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => hC) x
  have he {x} (hx : x ∈ tsupport φ) : g x = C := indicator_of_mem hx _
  unfold incrementPair
  refine (norm_integral_le_of_norm_le (hg.add (hg.comp_add_right (t • z))) ?_).trans_eq ?_
  · filter_upwards with x
    rw [Pi.add_apply, norm_mul]
    have hb := mul_le_mul (increment_bound hφ x z t) (increment_bound hu x z t)
      (norm_nonneg _) (by positivity)
    by_cases hx : x ∈ tsupport φ
    · exact hb.trans ((he hx).symm.le.trans (le_add_of_nonneg_right (hp _)))
    by_cases hy : x + t • z ∈ tsupport φ
    · exact hb.trans ((he hy).symm.le.trans (le_add_of_nonneg_left (hp _)))
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, sub_zero,
      zero_div, norm_zero, zero_mul]
    exact add_nonneg (hp _) (hp _)
  · simp only [Pi.add_apply]
    rw [integral_add hg (hg.comp_add_right _), integral_add_right_eq_self]
    unfold g
    rw [integral_indicator hc.isCompact.measurableSet, setIntegral_const, smul_eq_mul]
    unfold C
    ring

/-- The two directional quotients give the required Gaussian second moment. -/
private theorem gaussian_pair_limit (hf : ∀ j, LipschitzWith K (f j)) (hu : LipschitzWith K u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) (ha : Tendsto a atTop (𝓝[>] 0))
    (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ z : Space n, heatDensity n 1 ‖z‖ * incrementPair φ (f j) (a j) z)
      atTop (𝓝 (2 * ∫ x, fderiv ℝ u x (gradient φ x))) := by
  rw [← differential_pair hu (test_deriv_int hφ hc)]
  let C := 2 * volume.real (tsupport φ) * J * K
  refine tendsto_integral_of_dominated_convergence _ ?_ ((heatDensity_second_int n).mul_const C)
    ?_ ?_
  · intro j
    have hj := (hf j).continuous
    have h := hφ.continuous
    have hm : Continuous (fun p : Space n × Space n =>
        ((φ (p.2 + a j • p.1) - φ p.2) / a j) * ((f j (p.2 + a j • p.1) - f j p.2) / a j)) := by
      fun_prop
    have hm' : StronglyMeasurable (incrementPair φ (f j) (a j)) :=
      hm.stronglyMeasurable.integral_prod_right'
    exact (heatDensity_integrable n one_pos).1.mul hm'.aestronglyMeasurable
  · intro j
    filter_upwards with z
    have hp := heatDensity_nonneg n one_pos ‖z‖
    rw [norm_mul, Real.norm_of_nonneg hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (incrementPair_bound (hf j) hφ hc (a j) z) hp
  · exact .of_forall fun z => (incrementPair_limit hf hu ht ha hφ hc z).const_mul _

/-- A moving uniformly Lipschitz family converging pointwise has the expected weak
heat difference limit against every compactly supported Lipschitz test. -/
theorem symmetric_limit (hf : ∀ j, LipschitzWith K (f j)) (hu : LipschitzWith K u)
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x))) (ha : Tendsto a atTop (𝓝[>] 0))
    (hφ : LipschitzWith J φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, φ x * ((f j x - heatAverage (a j) (f j) x) / a j)) atTop
      (𝓝 (∫ x, fderiv ℝ u x (gradient φ x))) := by
  have hs : Tendsto (fun j => Real.sqrt (a j)) atTop (𝓝[>] 0) := by
    obtain ⟨h, h'⟩ := tendsto_nhdsWithin_iff.mp ha
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.sqrt, ?_⟩
    filter_upwards [h'] with j hj
    exact Real.sqrt_pos.mpr hj
  have hl := (gaussian_pair_limit hf hu ht hs hφ hc).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hl
  apply hl.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin] with j hj
  change 0 < a j at hj
  have he := heat_symmetric (hf j) (hφ.continuous.integrable_of_hasCompactSupport hc)
    (Real.sqrt_pos.mpr hj)
  rw [Real.sq_sqrt hj.le] at he
  exact (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (he.symm.trans (mul_comm _ _))

end Weighted
