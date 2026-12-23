-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedBase

@[expose] public section

/-! # Boundary averages as limits of shell averages

Use Mathlib's Haar decomposition into direction and radius. The radial
integral has a continuous integrand for continuous data, so a one-sided
derivative recovers the boundary value.
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace

variable {n : ℕ} {R h : ℝ} {p v : Space n} {g : Space n → ℝ}

/-- Polar coordinates with the angular integration performed first. -/
theorem polar_integral [Nontrivial (Space n)] {f : Space n → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
      ∫ w : sphere (0 : Space n) 1, f (r • (w : Space n)) ∂volume.toSphere := by
  let E := homeomorphUnitSphereProd (Space n)
  let G := fun x : ({0}ᶜ : Set (Space n)) => f x
  have hi : Integrable G (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hm := MeasurePreserving.symm E.toMeasurableEquiv
    (volume.measurePreserving_homeomorphUnitSphereProd (E := Space n))
  have hG := (hm.integrable_comp_emb E.symm.measurableEmbedding).mpr hi
  change Integrable (G ∘ E.symm) _ at hG
  have he := hm.integral_comp E.symm.measurableEmbedding G
  change (∫ x, (G ∘ E.symm) x ∂_) = _ at he
  rw [integral_prod_symm _ hG] at he
  unfold G E at he
  simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe,
    finrank_euclideanSpace_fin] at he
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := volume) (0 : Space n),
      ← integral_subtype_comap (measurableSet_singleton _).compl f, ← he]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (show Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.val ^ (n - 1))) from
      (measurable_subtypeVal.pow_const _).real_toNNReal)]
  rw [integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r ^ (n - 1)) •
    ∫ w : sphere (0 : Space n) 1, f (r • (w : Space n)) ∂volume.toSphere)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

/-- Integrate the normal component of a scalar times a fixed vector on an open shell. -/
private theorem polar_shell [Nontrivial (Space n)] (hg : Continuous g)
    (hR : 0 < R) (hh : 0 < h) (p v : Space n) :
    (∫ y in {y : Space n | ‖y‖ ∈ Ioo R (R + h)}, g (p + y) * (⟪y, v⟫_ℝ / ‖y‖)) =
      ∫ r in R..R + h, r ^ (n - 1) *
        ∫ w : sphere (0 : Space n) 1, g (p + r • (w : Space n)) * ⟪(w : Space n), v⟫_ℝ
          ∂volume.toSphere := by
  let s := {y : Space n | ‖y‖ ∈ Ioo R (R + h)}
  let f := fun y => g (p + y) * (⟪y, v⟫_ℝ / ‖y‖)
  have hs : MeasurableSet s := continuous_norm.measurable measurableSet_Ioo
  have hi : Integrable (s.indicator f) := by
    let K := closedBall (0 : Space n) (R + h) ∩ {y | R ≤ ‖y‖}
    have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    have hc : ContinuousOn f K := by
      unfold f
      exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div₀ (by fun_prop) (by fun_prop)
        (fun y hy => (hR.trans_le hy.2).ne'))
    refine ((hc.integrableOn_compact hk).mono_set ?_).integrable_indicator hs
    exact fun y hy => ⟨mem_closedBall_zero_iff.mpr hy.2.le, hy.1.le⟩
  rw [← integral_indicator hs, polar_integral hi,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le), integral_Ioc_eq_integral_Ioo]
  have hsub : Ioo R (R + h) ⊆ Ioi 0 := fun _ hx => hR.trans hx.1
  conv_rhs => rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hz (w : sphere (0 : Space n) 1) : ‖r • (w : Space n)‖ = r := by
    rw [norm_smul_of_nonneg hr.out.le, norm_eq_of_mem_sphere, mul_one]
  by_cases hx : r ∈ Ioo R (R + h)
  · rw [indicator_of_mem hx]
    apply congrArg (r ^ (n - 1) * ·)
    apply integral_congr_ae
    filter_upwards with w
    rw [indicator_of_mem (show r • (w : Space n) ∈ s by simp only [s, mem_ofPred_eq, hz, hx])]
    unfold f
    rw [hz, real_inner_smul_left, mul_div_cancel_left₀ _ hr.out.ne']
  · have hn (w : sphere (0 : Space n) 1) : r • (w : Space n) ∉ s := by
      simp only [s, mem_ofPred_eq, hz, hx, not_false_eq_true]
    simp only [indicator_of_notMem hx, indicator_of_notMem (hn _), integral_zero, mul_zero]

/-- As the shell shrinks, its normal component per unit thickness converges
to the surface integral on the inner sphere. -/
theorem shell_average_limit [Nontrivial (Space n)] (hg : Continuous g) (hR : 0 < R)
    (p v : Space n) :
    Tendsto (fun h => (∫ y in {y : Space n | ‖y‖ ∈ Ioo R (R + h)},
      g (p + y) * (⟪y, v⟫_ℝ / ‖y‖)) / h) (𝓝[>] 0)
      (𝓝 (R ^ (n - 1) * ∫ w : sphere (0 : Space n) 1,
        g (p + R • (w : Space n)) * ⟪(w : Space n), v⟫_ℝ ∂volume.toSphere)) := by
  let F := fun r : ℝ => r ^ (n - 1) * ∫ w : sphere (0 : Space n) 1,
    g (p + r • (w : Space n)) * ⟪(w : Space n), v⟫_ℝ ∂volume.toSphere
  have hc : Continuous F := by
    apply Continuous.mul (by fun_prop)
    have hh := continuous_parametric_integral_of_continuous (μ := volume.toSphere)
      (f := fun (r : ℝ) (w : sphere (0 : Space n) 1) =>
        g (p + r • (w : Space n)) * ⟪(w : Space n), v⟫_ℝ)
      (by unfold Function.uncurry; fun_prop) isCompact_univ
    simpa only [setIntegral_univ] using hh
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable R R)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [polar_shell hg hR hh, intervalIntegral.integral_same, sub_zero, smul_eq_mul, inv_mul_eq_div]

end Weighted
