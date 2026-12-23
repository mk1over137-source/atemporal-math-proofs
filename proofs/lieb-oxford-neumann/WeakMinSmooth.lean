module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMin

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {ρ : ℝ} {x : V} {u : ℕ → V → ℝ}
  {G : Lp V 2 (volume.restrict (ball (0:V) B))}

private def excess (K : ℝ≥0) (f : V → ℝ) (x : V) :=
  (max (‖fderiv ℝ f x‖ - K) 0)^2

private theorem excess_int (B : ℝ) (K : ℝ≥0) (hf : LipschitzWith L f) :
    IntegrableOn (excess K f) (ball (0:V) B) := by
  have hm : Measurable (excess K f) :=
    (((measurable_fderiv ℝ f).norm.sub measurable_const).max measurable_const).pow_const 2
  refine (integrableOn_const (C := (L:ℝ)^2) measure_ball_lt_top.ne).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [excess, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right ..)
    (max_le ((sub_le_self _ K.coe_nonneg).trans (norm_fderiv_le_of_lipschitz ℝ hf))
      L.coe_nonneg) 2

private theorem excess_le (hf : LipschitzWith L f)
    (hb : ∀ᵐ x ∂volume.restrict (ball (0:V) B), ‖G x‖ ≤ K) :
    (∫ x in ball (0:V) B, excess K f x) ≤ dist (plateGrad B f) G ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_mono_ae (excess_int B K hf) (L2.integrable_inner _ _)
  filter_upwards [hb,plateGrad_ae B hf,Lp.coeFn_sub (plateGrad B f) G] with x hx hfx hsub
  rw [real_inner_self_eq_norm_sq,hsub,Pi.sub_apply,hfx,excess]
  apply pow_le_pow_left₀ (le_max_right ..) _ 2
  apply max_le _ (norm_nonneg _)
  apply le_trans _ (norm_sub_norm_le (gradient f x) (G x))
  rw [gradient,LinearIsometryEquiv.norm_map]
  exact sub_le_sub_left hx _

private theorem excess_translate (K : ℝ≥0) (hf : LipschitzWith L f)
    (hx : x ∈ closedBall (0:V) (B-ρ)) :
    IntegrableOn (fun z => excess K f (x+z)) (ball (0:V) ρ) ∧
    (∫ z in ball (0:V) ρ, excess K f (x+z)) ≤ ∫ y in ball (0:V) B, excess K f y := by
  let F := (ball (0:V) B).indicator (excess K f)
  have hi : Integrable F := (excess_int B K hf).integrable_indicator measurableSet_ball
  have ht := hi.comp_add_left x
  have he : EqOn (fun z => F (x+z)) (fun z => excess K f (x+z)) (ball (0:V) ρ) := by
    intro z hz
    have hs : x+z ∈ ball (0:V) B := by
      apply mem_ball_zero_iff.mpr
      exact (norm_add_le ..).trans_lt
        ((add_lt_add_of_le_of_lt (mem_closedBall_zero_iff.mp hx)
          (mem_ball_zero_iff.mp hz)).trans_eq (sub_add_cancel B ρ))
    exact indicator_of_mem hs _
  refine ⟨ht.integrableOn.congr_fun he measurableSet_ball,?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball he]
  have hn : 0 ≤ᵐ[volume] (fun z => F (x+z)) :=
    Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  apply (setIntegral_le_integral ht hn).trans_eq
  rw [integral_add_left_eq_self]
  exact integral_indicator measurableSet_ball

/-- At any fixed averaging scale, closeness to a bounded field gives
a uniform bound on the averaged derivative. -/
theorem weakMin_smooth_lip (hf : LipschitzWith L f) (hρ : 0 < ρ)
    (hb : ∀ᵐ x ∂volume.restrict (ball (0:V) B), ‖G x‖ ≤ K)
    (hc : dist (plateGrad B f) G ^ 2 ≤ volume.real (ball (0:V) ρ)) :
    LipschitzOnWith (K+2) (ballSmooth ρ f) (closedBall (0:V) (B-ρ)) := by
  have hM : 0 < volume.real (ball (0:V) ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:V) hρ).ne' measure_ball_lt_top.ne
  refine (convex_closedBall (0:V) (B-ρ)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (ballSmooth_gradient hf hρ x).hasFDerivWithinAt) ?_
  intro y hy
  obtain ⟨hi,ht⟩ := excess_translate K hf hy
  have hk : IntegrableOn (fun _ : V => (K:ℝ)+1) (ball 0 ρ) :=
    integrableOn_const measure_ball_lt_top.ne
  have he : ‖∫ z in ball (0:V) ρ, fderiv ℝ f (y+z)‖ ≤
      ∫ z in ball (0:V) ρ, (K:ℝ)+1 + excess K f (y+z) := by
    apply norm_integral_le_of_norm_le (Integrable.add hk hi)
    filter_upwards with z
    simp only [excess,Pi.add_apply]
    let q := ‖fderiv ℝ f (y+z)‖ - K
    have hq := le_max_left q (0:ℝ)
    have hs := sq_nonneg (max q 0 - (1/2:ℝ))
    unfold q at hq hs
    linarith only [hq,hs]
  rw [integral_add hk hi, setIntegral_const, smul_eq_mul] at he
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_add, NNReal.coe_ofNat,
    setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM]
  linarith only [he,ht,(excess_le hf hb).trans hc]

end Neumann
