-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedWeak

@[expose] public section

/-! # The strong graph gives distributional derivatives

Mathlib's `LipschitzWith.integral_lineDeriv_mul_eq` passes translated
difference quotients to the limit. Use it on each approximant and pass
both pairings to the limit by continuity in L².
-/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

private theorem lipschitz_ibp {J K : ℝ≥0} {f φ : Space n → ℝ} {s : Set (Space n)}
    (hf : LipschitzWith J f) (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ s) (v : Space n) :
    (∫ x in s, φ x * fderiv ℝ f x v) = -(∫ x in s, fderiv ℝ φ x v * f x) := by
  have off : ∀ x ∉ s, φ x * fderiv ℝ f x v = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_mul]
  have off' : ∀ x ∉ s, fderiv ℝ φ x v * f x = 0 := by
    intro x hx
    have sub := (tsupport_fderiv_apply_subset ℝ v).trans hs
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx), zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero off,
    setIntegral_eq_integral_of_forall_compl_eq_zero off', ← integral_neg]
  refine Eq.trans ?_ ((hf.integral_lineDeriv_mul_eq (μ := volume) hφ hc v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hφ.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv, map_neg, neg_mul]

theorem tendsto_pairing {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    (L : E →L[ℝ] ℝ) {ψ : X → ℝ} {f : ℕ → X → E} {g : X → E} {ε : ℕ → ℝ}
    (hψ : MemLp ψ 2 μ) (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (he : Tendsto ε atTop (𝓝 0)) (hb : ∀ j, (∫ x, ‖f j x - g x‖ ^ 2 ∂μ) ≤ ε j) :
    Tendsto (fun j => ∫ x, ψ x * L (f j x) ∂μ) atTop (𝓝 (∫ x, ψ x * L (g x) ∂μ)) := by
  have ht : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [Real.sqrt_zero] using he.sqrt)
    intro j
    rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
        ((hf j).sub hg).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, Real.sqrt_eq_rpow,
      one_div] using Real.sqrt_le_sqrt (hb j)
  have pairing (w : X → E) (hw : MemLp w 2 μ) :
      ⟪hψ.toLp ψ, L.compLp (hw.toLp w)⟫_ℝ = ∫ x, ψ x * L (w x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp, L.coeFn_compLp (hw.toLp w), hw.coeFn_toLp] with x hx hy hz
    rw [Real.inner_apply, hx, hy, hz]
  have hc : Tendsto (fun j => L.compLp ((hf j).toLp (f j))) atTop
      (𝓝 (L.compLp (hg.toLp g))) := ((L.compLpL 2 μ).continuous.tendsto _).comp ht
  rw [← pairing g hg]
  apply (tendsto_const_nhds.inner (𝕜 := ℝ) hc).congr'
  exact .of_forall fun j => pairing _ (hf j)

/-- Every pair in the strong Lipschitz graph satisfies the weak derivative identity. -/
theorem H1.weak {D : Domain n} {u : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    (h : H1 D u G) : WeakH1 D u G := by
  obtain ⟨hm, hu, hG, ha⟩ := h
  refine ⟨hm, hu, hG, ?_⟩
  intro φ hφ hc hs v
  obtain ⟨K, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  obtain ⟨ε, _, hp, he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose J f hf hu' hG' using fun j => ha (ε j) (hp j)
  have hmem := fun j => h1_lipschitz D (hf j)
  have ht := tendsto_pairing (ContinuousLinearMap.apply ℝ ℝ v)
    (hφ.continuous.memLp_of_hasCompactSupport hc) (fun j => (hmem j).2.2.1) hG he hG'
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht' := tendsto_pairing (ContinuousLinearMap.id ℝ ℝ)
    (hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)) (fun j => (hmem j).2.1) hu he
    (by simpa only [Real.norm_eq_abs, sq_abs] using hu')
  exact tendsto_nhds_unique_of_eventuallyEq ht ht'.neg
    (.of_forall fun j => lipschitz_ibp (hf j) hl hc hs v)

end Weighted
