-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDriftBase

@[expose] public section

/-! # Weak limits of directional derivatives and variable drift

A diagonal choice of positive steps gives convergence of directional derivatives.
For a spatially varying direction, approximate it in L¹ on the compact support
of the test. The uniform Lipschitz bound controls the resulting errors.
-/

noncomputable section
namespace Weighted

open Set Filter MeasureTheory Metric
open scoped Topology NNReal

variable {n : ℕ} {K : ℝ≥0} {a : ℕ → ℝ} {f : ℕ → Space n → ℝ}
  {u w φ : Space n → ℝ} {D : Space n → Space n}

/-- A diagonal sequence of shrinking increments tests the directional derivatives. -/
theorem direction_limit (hf : ∀ j, LipschitzWith K (f j))
    (hu : LipschitzWith K u) (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hw : Integrable w) (v : Space n) :
    Tendsto (fun j => ∫ x, w x * fderiv ℝ (f j) x v) atTop (𝓝 (∫ x, w x * fderiv ℝ u x v)) := by
  let X := fun j => ∫ x, w x * fderiv ℝ (f j) x v
  let Y := fun (j : ℕ) (t : ℝ) => ∫ x, w x * ((f j (x + t • v) - f j x) / t)
  obtain ⟨δ, _, hp, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have small (j : ℕ) : ∃ t ∈ Ioc (0 : ℝ) (δ j), dist (Y j t) (X j) < δ j := by
    have h : Tendsto (Y j) (𝓝[>] 0) (𝓝 (X j)) := by
      have he : X j = ∫ x, lineDeriv ℝ (f j) x v * w x := by
        apply integral_congr_ae
        filter_upwards [(hf j).ae_differentiableAt] with x hx
        rw [hx.lineDeriv_eq_fderiv, mul_comm]
      rw [he]
      have h' := (hf j).integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hw v
      simpa only [Y, smul_eq_mul, div_eq_inv_mul, mul_comm (w _)] using h'
    exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (hp j))).and
      (Metric.tendsto_nhds.mp h _ (hp j))).exists
  choose b hb hdist using small
  have hbt : Tendsto b atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨squeeze_zero (fun j => (hb j).1.le) (fun j => (hb j).2) hd,
      .of_forall fun j => (hb j).1⟩
  have hy := fixed_increment_limit hf hu ht hbt hw v
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [zero_add] using hd.add hy)
  intro j
  exact (dist_triangle _ (Y j (b j)) _).trans
    (add_le_add (by rw [dist_comm]; exact (hdist j).le) le_rfl)

/-- A finite-valued direction gives a finite sum of fixed-direction tests. -/
private theorem simple_pairing {F : Space n → Space n → ℝ}
    (hf : ∀ x, LipschitzWith K (F x)) (hz : ∀ x, F x 0 = 0)
    (hm : ∀ v, Measurable (fun x => F x v)) (hw : Integrable w)
    (S : SimpleFunc (Space n) (Space n)) :
    (∫ x, w x * F x (S x)) =
      ∑ v ∈ S.range, ∫ x, (S ⁻¹' {v}).indicator w x * F x v := by
  have hi (v : Space n) (_ : v ∈ S.range) :
      Integrable (fun x => (S ⁻¹' {v}).indicator w x * F x v) := by
    apply (hw.indicator (S.measurableSet_fiber v)).mul_bdd
      (hm v).aestronglyMeasurable (c := K * ‖v‖)
    filter_upwards with x
    simpa only [hz, sub_zero] using (hf x).norm_sub_le v 0
  rw [← integral_finsetSum S.range hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_eq_single_of_mem (S x) (S.mem_range_self x)]
  · rw [indicator_of_mem (show x ∈ S ⁻¹' {S x} from rfl)]
  · intro v _ hv
    rw [indicator_of_notMem (show x ∉ S ⁻¹' {v} from Ne.symm hv), zero_mul]

/-- The pairing changes by at most a constant times the L¹ error in the direction. -/
private theorem change_direction {F : Space n → Space n → ℝ} {C : ℝ}
    {μ : Measure (Space n)} {E : Space n → Space n}
    (hf : ∀ x, LipschitzWith K (F x)) (hz : ∀ x, F x 0 = 0)
    (hm : ∀ d, Measurable d → Measurable (fun x => F x (d x)))
    (hw : Measurable w) (hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (hd : Measurable D) (hi : Integrable D μ) (he : Measurable E) (hj : Integrable E μ) :
    dist (∫ x, w x * F x (D x) ∂μ) (∫ x, w x * F x (E x) ∂μ) ≤
      (∫ x, ‖E x - D x‖ ∂μ) * (C * K) := by
  have h (d : Space n → Space n) (hd' : Measurable d) (hi' : Integrable d μ) :
      Integrable (fun x => w x * F x (d x)) μ := by
    apply Integrable.bdd_mul _ hw.aestronglyMeasurable hb
    refine (hi'.norm.const_mul K).mono' (hm d hd').aestronglyMeasurable ?_
    filter_upwards with x
    simpa only [hz, sub_zero] using (hf x).norm_sub_le (d x) 0
  rw [dist_comm, dist_eq_norm, ← integral_sub (h E he hj) (h D hd hi),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hj.sub hi).norm.mul_const (C * K))
  filter_upwards [hb] with x hx
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul hx ((hf x).norm_sub_le (E x) (D x)) (norm_nonneg _)
    ((norm_nonneg _).trans hx)).trans_eq ?_
  rw [Pi.sub_apply]
  ring

/-- Fixed-direction limits against all L¹ tests extend to simple directions. -/
private theorem simple_limit {F : ℕ → Space n → Space n → ℝ} {G : Space n → Space n → ℝ}
    (hf : ∀ j x, LipschitzWith K (F j x)) (hz : ∀ j x, F j x 0 = 0)
    (hm : ∀ j v, Measurable (fun x => F j x v))
    (hg : ∀ x, LipschitzWith K (G x)) (hg0 : ∀ x, G x 0 = 0)
    (hgm : ∀ v, Measurable (fun x => G x v))
    (ht : ∀ ψ : Space n → ℝ, Integrable ψ → ∀ v, Tendsto
      (fun j => ∫ x, ψ x * F j x v) atTop (𝓝 (∫ x, ψ x * G x v)))
    (hw : Integrable w) (S : SimpleFunc (Space n) (Space n)) :
    Tendsto (fun j => ∫ x, w x * F j x (S x)) atTop (𝓝 (∫ x, w x * G x (S x))) := by
  simp_rw [fun j => simple_pairing (hf j) (hz j) (hm j) hw S, simple_pairing hg hg0 hgm hw S]
  exact tendsto_finsetSum S.range fun v _ => ht _ (hw.indicator (S.measurableSet_fiber v)) v

/-- A finite-volume restriction to the test support allows integrable directions. -/
private theorem variable_limit {F : ℕ → Space n → Space n → ℝ} {G : Space n → Space n → ℝ}
    (hf : ∀ j x, LipschitzWith K (F j x)) (hz : ∀ j x, F j x 0 = 0)
    (hm : ∀ j d, Measurable d → Measurable (fun x => F j x (d x)))
    (hg : ∀ x, LipschitzWith K (G x)) (hg0 : ∀ x, G x 0 = 0)
    (hgm : ∀ d, Measurable d → Measurable (fun x => G x (d x)))
    (ht : ∀ ψ : Space n → ℝ, Integrable ψ → ∀ v, Tendsto
      (fun j => ∫ x, ψ x * F j x v) atTop (𝓝 (∫ x, ψ x * G x v)))
    (hd : Measurable D) (hi : IntegrableOn D (tsupport φ))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, φ x * F j x (D x)) atTop (𝓝 (∫ x, φ x * G x (D x))) := by
  let μ := volume.restrict (tsupport φ)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hc.isCompact.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C :=
    (ae_restrict_mem hc.isCompact.measurableSet).mono hC
  have he (g : Space n → ℝ) : (∫ x, φ x * g x ∂μ) = ∫ x, φ x * g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  apply pairing_limit_of_approximation
  intro ε hε
  have hlim := (tendsto_integral_norm_approxOn_sub hd hi).mul_const (C * K)
  rw [zero_mul] at hlim
  obtain ⟨i, hi'⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let S := SimpleFunc.approxOn D hd (range D ∪ {0}) 0 (by simp) i
  have hs : Integrable (⇑S) μ := S.integrable_of_isFiniteMeasure
  have h := simple_limit hf hz (fun j v => hm j (fun _ => v) measurable_const)
    hg hg0 (fun v => hgm (fun _ => v) measurable_const) ht
    (hφ.integrable_of_hasCompactSupport hc) S
  refine ⟨_, _, h, ?_, ?_⟩
  · intro j
    have hle := change_direction (hf j) (hz j) (hm j) hφ.measurable hb hd hi S.measurable hs
    rw [he, he] at hle
    exact hle.trans hi'.le
  · have hle := change_direction hg hg0 hgm hφ.measurable hb hd hi S.measurable hs
    rw [he, he] at hle
    exact hle.trans hi'.le

/-- A variable backward displacement tests the forward derivative in the drift direction. -/
theorem drift_limit (hf : ∀ j, LipschitzWith K (f j))
    (hu : LipschitzWith K u) (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hd : Continuous D)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j => ∫ x, φ x * ((f j x - f j (x - a j • D x)) / a j)) atTop
      (𝓝 (∫ x, φ x * fderiv ℝ u x (D x))) := by
  let F := fun (j : ℕ) (x v : Space n) => (f j (x + a j • v) - f j x) / a j
  let G := fun x v => fderiv ℝ u x v
  have hm (j : ℕ) (d : Space n → Space n) (hm' : Measurable d) :
      Measurable (fun x => F j x (d x)) := by
    have hj := (hf j).continuous.measurable
    unfold F
    fun_prop
  have hg (x : Space n) : LipschitzWith K (G x) :=
    ContinuousLinearMap.lipschitzWith_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu)
  have hgm (d : Space n → Space n) (hm' : Measurable d) : Measurable (fun x => G x (d x)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space n) (F := ℝ)).continuous.measurable.comp
      ((measurable_fderiv ℝ u).prodMk hm')
  have h := variable_limit (F := F) (G := G)
    (fun j x => increment_lip (hf j) x (a j)) (by simp [F]) hm hg (by simp [G]) hgm
    (fun _ => fixed_increment_limit hf hu ht ha) hd.neg.measurable
    (hd.neg.continuousOn.integrableOn_compact hc.isCompact) hφ hc
  simpa only [F, G, Pi.neg_apply, smul_neg, ← sub_eq_add_neg, map_neg,
    ← integral_neg, ← mul_neg, ← neg_div, neg_sub, neg_neg] using h.neg

end Weighted
