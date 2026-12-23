module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TransportBase

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace NNReal
noncomputable section
namespace Neumann.Endpoint.Pair
open Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! Exact volume of the lens of two equal-radius balls in three dimensions. -/
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "P₂" => WithLp 2 (ℝ × V₂)

lemma volume_pack (A : Set V) :
    packVolume.real A = 3/(4*Real.pi) * volume.real A := by
  rw [packVolume, Measure.real, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma volume_ball (x : V) {R : ℝ} (hR : 0 ≤ R) :
    packVolume.real (ball x R) = R^3 := by
  rw [volume_pack, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

private theorem orient (v : V) :
    ∃ e : P₂ ≃ₗᵢ[ℝ] V, e (WithLp.toLp 2 (‖v‖, (0:V₂))) = v := by
  have hd : Module.finrank ℝ P₂ = Module.finrank ℝ V := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × V₂)).finrank_eq, Module.finrank_prod]
    simp
  let e := (stdOrthonormalBasis ℝ P₂).equiv (stdOrthonormalBasis ℝ V) (finCongr hd)
  let x : P₂ := WithLp.toLp 2 (‖v‖, (0:V₂))
  have he : ‖e x‖ = ‖v‖ := by
    rw [e.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(‖v‖ : ℝ)‖ ^ 2 + ‖(0:V₂)‖ ^ 2 = ‖v‖ ^ 2
    simp
  exact ⟨_,show (e.trans ((ℝ ∙ (e x - v))ᗮ.reflection)) x = v from Submodule.reflection_sub he⟩

private def slice (R h : ℝ) :=
  (Iic (R-h)).indicator (fun t : ℝ => (R^2-(h+t)^2) * Real.pi)

private lemma slice_integral {R h : ℝ} (hh : h ≤ R) :
    (∫ t : ℝ, slice R h ‖t‖) = (2*Real.pi/3)*(2*R+h)*(R-h)^2 := by
  rw [integral_fun_norm_addHaar (volume : Measure ℝ) (slice R h)]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul]
  unfold slice
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hh), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ => R^2) (g := fun x => (h+x)^2)
      intervalIntegrable_const ((show Continuous (fun x : ℝ => (h+x)^2) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x^2), integral_pow]
  norm_num
  ring

private lemma slice_iff {t h R b : ℝ} (hh : 0 ≤ h) :
    ((t-h)^2+b^2 < R^2 ∧ (t+h)^2+b^2 < R^2) ↔
      b^2 < R^2 - (h+‖t‖)^2 := by
  rw [Real.norm_eq_abs]
  rcases le_total 0 t with h'|h'
  · rw [abs_of_nonneg h']
    constructor
    · intro h; linarith [h.2]
    · intro h; constructor <;> nlinarith
  · rw [abs_of_nonpos h']
    constructor
    · intro h; linarith [h.1]
    · intro h; constructor <;> nlinarith

private lemma two_volume (R h t : ℝ) (hh : 0 ≤ h) (hR : 0 < R) :
    volume.real {z : V₂ | ‖z‖^2 < R^2 - (h+‖t‖)^2} = slice R h ‖t‖ := by
  have hp : 0 ≤ h+‖t‖ := by positivity
  by_cases ht : ‖t‖ ≤ R-h
  · have he : 0 ≤ R^2-(h+‖t‖)^2 := by nlinarith
    have E : {z : V₂ | ‖z‖^2 < R^2 - (h+‖t‖)^2} =
        ball (0:V₂) (Real.sqrt (R^2-(h+‖t‖)^2)) := by
      ext z
      rw [mem_ofPred, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt he]
    rw [E, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt he, slice,
      indicator_of_mem (mem_Iic.mpr ht)]
  · have E : {z : V₂ | ‖z‖^2 < R^2-(h+‖t‖)^2} = ∅ := by
      ext z
      simp only [mem_ofPred, notMem_empty, iff_false]
      nlinarith [sq_nonneg ‖z‖]
    rw [E, measureReal_empty, slice, indicator_of_notMem (mt mem_Iic.mp ht)]

theorem lens_volume (o v : V) {R : ℝ} (hv : ‖v‖ < R) :
    packVolume.real (ball (o+v) R ∩ ball (o-v) R) =
      (2*R+‖v‖)*(R-‖v‖)^2/2 := by
  have hr := (norm_nonneg v).trans_lt hv
  obtain ⟨e, he⟩ := orient v
  let A := ball (o+v) R ∩ ball (o-v) R
  have ha : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  let T : ℝ × V₂ → V := fun p => e (WithLp.toLp 2 p) + o
  have ht : MeasurePreserving T := (measurePreserving_add_right volume o).comp
    (e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ V₂))
  have hm := ha.preimage ht.measurable
  have hf : volume (T ⁻¹' A) ≠ ⊤ := by
    rw [ht.measure_preimage ha.nullMeasurableSet]
    exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hi : Integrable ((T ⁻¹' A).indicator (1 : ℝ × V₂ → ℝ)) := by
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have hfib (t : ℝ) : (Prod.mk t) ⁻¹' (T ⁻¹' A) =
      {z : V₂ | ‖z‖^2 < R^2 - (‖v‖+‖t‖)^2} := by
    ext z
    simp only [mem_preimage, T, A, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred]
    rw [show e (WithLp.toLp 2 (t,z)) + o - (o+v) =
        e (WithLp.toLp 2 (t,z) - WithLp.toLp 2 (‖v‖,(0:V₂))) by
          rw [map_sub, he]; abel,
        show e (WithLp.toLp 2 (t,z)) + o - (o-v) =
        e (WithLp.toLp 2 (t,z) + WithLp.toLp 2 (‖v‖,(0:V₂))) by
          rw [map_add, he]; abel,
        e.norm_map, e.norm_map, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
        ← sq_lt_sq₀ (norm_nonneg _) hr.le, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
    change (‖t-‖v‖‖^2+‖z-(0:V₂)‖^2 < R^2 ∧ ‖t+‖v‖‖^2+‖z+(0:V₂)‖^2 < R^2) ↔ _
    rw [sub_zero,add_zero,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    exact slice_iff (norm_nonneg _)
  have heq (t : ℝ) :
      (∫ z : V₂, (T ⁻¹' A).indicator (1 : ℝ × V₂ → ℝ) (t,z)) = slice R ‖v‖ ‖t‖ := by
    rw [← two_volume _ _ _ (norm_nonneg _) hr, ← hfib, ← integral_indicator_one
      (show MeasurableSet ((Prod.mk t) ⁻¹' (T ⁻¹' A)) from hm.preimage (by fun_prop))]
    rfl
  rw [volume_pack, ← ht.measureReal_preimage ha.nullMeasurableSet, ← integral_indicator_one hm]
  rw [Measure.volume_eq_prod ℝ V₂] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [heq]
  rw [slice_integral hv.le]
  field_simp
  ring

end Neumann.Endpoint.Pair
