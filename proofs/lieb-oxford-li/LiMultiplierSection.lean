module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierLens

@[expose] public section

/-! Lower bound for the volume of two intersecting balls in Li §3.
The orienting isometry and Fubini argument adapt the equal-radii
proof in PairVolume.lean to unequal radii. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
open LiMass.Grid
variable {h : R3 → ℝ} {cap decay : ℝ}

open Neumann.Endpoint
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "P₂" => WithLp 2 (ℝ × V₂)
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


private theorem fiberVolume (R : ℝ) :
    R * Real.pi ≤ volume.real {z : V₂ | ‖z‖^2 < R} := by
  rcases le_total 0 R with h|h
  · have he : {z : V₂ | ‖z‖^2 < R} = ball (0:V₂) (Real.sqrt R) := by
      ext z
      rw [mem_ofPred, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt h]
    rw [he, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt h]
  · exact (mul_nonpos_of_nonpos_of_nonneg h Real.pi_pos.le).trans measureReal_nonneg

/-- The separation-two lens formula bounds the overlap below for smaller separations in the
partial-overlap range. -/
theorem lens_lower {u v : ℝ} (hv : 0 < v) (h1 : 2 ≤ u+v) (h2 : u-v ≤ 2) (h3 : v ≤ u)
    (x : R3) (hx : ‖x‖ ≤ 2) :
    (u+v-2)^2 * (4+4*(u+v)-3*(u-v)^2)/32 ≤
      raw.space.real (ball 0 u ∩ ball x v) := by
  obtain ⟨e,he⟩ := orient (-x)
  rw [norm_neg] at he
  let A := ball (0:R3) u ∩ ball x v
  have ha : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  let T : ℝ × V₂ → R3 := fun p => e (WithLp.toLp 2 p) + x
  have ht : MeasurePreserving T := (measurePreserving_add_right volume x).comp
    (e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ V₂))
  have hm := ha.preimage ht.measurable
  have hf : volume (T ⁻¹' A) ≠ ⊤ := by
    rw [ht.measure_preimage ha.nullMeasurableSet]
    exact ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  let G := (T ⁻¹' A).indicator (1 : ℝ × V₂ → ℝ)
  have hi : Integrable G := (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have hfib (t : ℝ) : (Prod.mk t) ⁻¹' (T ⁻¹' A) =
      {z : V₂ | ‖z‖^2 < min (u^2 - (t-‖x‖)^2) (v^2 - t^2)} := by
    ext z
    simp only [mem_preimage, T, A, mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred,
      sub_zero, add_sub_cancel_right]
    rw [show e (WithLp.toLp 2 (t,z)) + x =
        e (WithLp.toLp 2 (t,z) - WithLp.toLp 2 (‖x‖,(0:V₂))) by
          rw [map_sub, he]; abel,
        e.norm_map, e.norm_map, ← sq_lt_sq₀ (norm_nonneg _) (hv.le.trans h3),
        ← sq_lt_sq₀ (norm_nonneg _) hv.le, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
    change (‖t-‖x‖‖^2+‖z-(0:V₂)‖^2 < u^2 ∧ ‖t‖^2+‖z‖^2 < v^2) ↔ _
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,lt_min_iff]
    constructor <;> intro hg <;> constructor <;> linarith
  have hg (t : ℝ) : zone u v t * Real.pi ≤ ∫ z : V₂, G (t,z) := by
    refine (mul_le_mul_of_nonneg_right (zone_mono h3 hv.le (norm_nonneg x) hx t)
      Real.pi_pos.le).trans ((fiberVolume _).trans_eq ?_)
    rw [← hfib, ← integral_indicator_one
      (show MeasurableSet ((Prod.mk t) ⁻¹' (T ⁻¹' A)) from hm.preimage (by fun_prop))]
    rfl
  rw [← zone_int h1 h2 h3, ← charge_volume,Pair.volume_pack,
    ← ht.measureReal_preimage ha.nullMeasurableSet, ← integral_indicator_one hm]
  rw [Measure.volume_eq_prod ℝ V₂] at hi ⊢
  rw [integral_prod G hi,intervalIntegral.integral_of_le (show 2-u ≤ v by linarith)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : Continuous (fun t => zone u v t * Real.pi) := by unfold zone; fun_prop
  have hn : 0 ≤ᵐ[volume] (fun t : ℝ => ∫ z : V₂, G (t,z)) :=
    ae_of_all _ fun t => integral_nonneg fun z => indicator_nonneg (fun _ _ => zero_le_one) _
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc (2-u) v) hi.integral_prod_left hn)
  exact integral_mono (hp.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hi.integral_prod_left.integrableOn hg

end YongLi
