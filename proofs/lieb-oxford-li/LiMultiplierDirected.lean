module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierDirection

@[expose] public section

/-! Tonelli and restriction to the local interval. All sign comparisons
are made before this restriction, as required in Li §3. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

private theorem real_lintegral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  simp [integral_undef hi]

/-- Enlarge the interval of radii in the local directed moment to all positive scales. -/
theorem dir_local_bound (hh : PositiveDensity h cap decay) (x : R3) (e : ℝ)
    {B : ℝ} (hB : 0 < B) :
    ENNReal.ofReal (moment h (Pdir e B h) x) ≤ ENNReal.ofReal (3*B^2) *
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ ω : S, ENNReal.ofReal (dirCore e B h t x ω) ∂unitSphereMeasure := by
  rw [dir_moment_identity hh x e hB, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ᵐ[unitSphereMeasure] dirCore e B h t x :=
    ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (pow_pos ht 5).le
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (scale h x))]
      (fun t => ∫ ω : S, dirCore e B h t x ω ∂unitSphereMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_nonneg_of_ae (hp t ht.1)
  refine (real_lintegral_bound hn).trans ?_
  refine le_trans ?_ (lintegral_mono_set (show Ioc (0:ℝ) (scale h x) ⊆ Ioi 0 from fun _ hp => hp.1))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact real_lintegral_bound (hp t ht.1)

/-- Integrate the local bound over centers and exchange the order of integration. -/
theorem dir_global_bound (hh : PositiveDensity h cap decay) (e : ℝ) {B : ℝ} (hB : 0 < B) :
    (∫⁻ x, ENNReal.ofReal (moment h (Pdir e B h) x) ∂ν) ≤
      ENNReal.ofReal (3*B^2) * dirEnergy e B h := by
  have : SFinite ν := by unfold Units.space; infer_instance
  have hm := hh.smooth.continuous.measurable
  have hm' : Measurable (fun p : R3 × ℝ =>
      ∫⁻ ω : S, ENNReal.ofReal (dirCore e B h p.2 p.1 ω) ∂unitSphereMeasure) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry dirCore flat
    fun_prop
  refine (lintegral_mono (μ:=ν) (fun x => dir_local_bound hh x e hB)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_lintegral_swap hm'.aemeasurable

/-- A finite bound on the directed energy gives both integrability and the corresponding
moment bound. -/
theorem directed_bound (hh : PositiveDensity h cap decay) {e B j : ℝ} (hB : 0 < B) (hj : 0 ≤ j)
    (he : dirEnergy e B h ≤ ENNReal.ofReal (35/(4*eta)*B^2*j)) :
    Integrable (moment h (Pdir e B h)) ν ∧
    (∫ x, moment h (Pdir e B h) x ∂ν) ≤ V B * j := by
  have heta : 0 < eta := by norm_num [eta]
  have hV : 0 ≤ V B * j := by unfold V; positivity
  have hn : 0 ≤ᵐ[ν] moment h (Pdir e B h) :=
    ae_of_all _ fun x => mul_nonneg (hh.pos x).le
      (mul_nonneg (weight_pos hh x).le (pdir_nn h x _ _))
  have he' := (dir_global_bound hh e hB).trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity),
    show 3*B^2*(35/(4*eta)*B^2*j) = V B * j by unfold V; ring] at he'
  have hi : Integrable (moment h (Pdir e B h)) ν := by
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal hn).mpr (he'.trans_lt ENNReal.ofReal_lt_top)⟩
    have hm := mass_pdir_measurable hh e B
    have hc := hh.smooth.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold moment weight
    fun_prop
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hV).mp ((real_lintegral_bound hn).trans he')⟩

end YongLi
