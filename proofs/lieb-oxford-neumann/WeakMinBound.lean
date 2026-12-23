module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinSmooth

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {ρ : ℝ} {x : V} {u : ℕ → V → ℝ}
  {G : Lp V 2 (volume.restrict (ball (0:V) B))}

private theorem avg_norm_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : 0 < ρ) {F : V → E} {C : ℝ}
    (h : ∀ z ∈ ball (0:V) ρ, ‖F z‖ ≤ C) :
    ‖⨍ z in ball (0:V) ρ, F z‖ ≤ C := by
  have hm : 0 < volume.real (ball (0:V) ρ) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:V) hρ).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm]
  have hi : IntegrableOn (fun _ : V => C) (ball 0 ρ) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using h z hz
  · rw [setIntegral_const,smul_eq_mul]

theorem ballSmooth_fixed_lip (hf : LipschitzWith L f) (hρ : 0 < ρ) :
    LipschitzWith L (ballSmooth ρ f) := by
  apply lipschitzOnWith_univ.mp
  refine (convex_univ : Convex ℝ (univ : Set V)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (ballSmooth_gradient hf hρ x).hasFDerivWithinAt) ?_
  intro y _
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact avg_norm_bound hρ (fun _ _ => norm_fderiv_le_of_lipschitz ℝ hf)

private theorem trans_int (hf : LipschitzWith L f) (x : V) (ρ : ℝ) :
    IntegrableOn (fun z => f (x+z)) (ball (0:V) ρ) := by
  have hc : Continuous (fun z => f (x+z)) :=
    hf.continuous.comp (continuous_const.add continuous_id)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:V) ρ)).mono_set
    ball_subset_closedBall

theorem ballSmooth_sub (hf : LipschitzWith L f) (hg : LipschitzWith K g) (x : V) (ρ : ℝ) :
    ballSmooth ρ f x - ballSmooth ρ g x = ballSmooth ρ (f-g) x := by
  simp only [ballSmooth, Pi.sub_apply, setAverage_eq, integral_sub (trans_int hf x ρ)
    (trans_int hg x ρ), smul_sub]

theorem ballSmooth_point (hf : LipschitzWith L f) (x : V)
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hl : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun i => ballSmooth (R i) f x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun i => (L:ℝ)*R i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul (L:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ ht
  refine Eventually.of_forall fun i => ?_
  have he : ballSmooth (R i) (fun _ => f x) x = f x :=
    setAverage_const (measure_ball_pos volume (0:V) (hR i)).ne' measure_ball_lt_top.ne _
  rw [dist_eq_norm, ← he, ballSmooth_sub hf (LipschitzWith.const (f x)), ballSmooth]
  apply avg_norm_bound (hR i)
  intro z hz
  change ‖f (x+z) - f x‖ ≤ _
  rw [← dist_eq_norm]
  apply (hf.dist_le_mul ..).trans
  rw [add_comm x z,dist_add_self_left]
  exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le L.coe_nonneg

theorem weakMin_dirichlet_dist (B : ℝ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    dirichlet B (f-g) = 3/(4*Real.pi) * dist (plateGrad B f) (plateGrad B g)^2 := by
  rw [dirichlet,plateGrad_dist_sq B hf hg]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, ae_restrict_of_ae hg.ae_differentiableAt]
    with x hx hy
  simp only [gradient, fderiv_sub hx hy, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem scaled_lip (hf : LipschitzWith K f) :
    LipschitzWith 1 (fun x => ((K:ℝ)+1)⁻¹ * f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < ((K:ℝ)+1)⁻¹), inv_mul_le_iff₀ (by positivity : (0:ℝ) < K+1)]
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq] at h
  linarith only [h,dist_nonneg (x := x) (y := y)]

/-- Lower semicontinuity on increasing interior balls, with a common
Lipschitz bound on the extensions and no hypothesis on the shell. -/
theorem weakMin_lower {R : ℕ → ℝ} {a : ℕ → ℝ} {A : ℝ}
    (hu : ∀ i, LipschitzWith K (u i)) (hf : LipschitzWith K f)
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hR : ∀ i, 0 ≤ R i ∧ R i ≤ B) (hl : Tendsto R atTop (𝓝 B))
    (he : ∀ i, dirichlet (R i) (u i) ≤ a i) (ha : Tendsto a atTop (𝓝 A)) :
    dirichlet B f ≤ A := by
  let c := ((K:ℝ)+1)⁻¹
  have hr : Tendsto (fun i => c^2*a i + (B^3-(R i)^3)) atTop (𝓝 (c^2*A)) := by
    have hj := (ha.const_mul (c^2)).add ((hl.pow 3).const_sub (B^3))
    rw [show c^2*A + (B^3-B^3) = c^2*A by ring] at hj
    exact hj
  apply le_of_mul_le_mul_left _ (by unfold c; positivity : 0 < c^2)
  rw [← dirichlet_scaled]
  apply le_of_tendsto (meshEnergy_tendsto (B := B) (scaled_lip hf).lipschitzOnWith)
  refine Eventually.of_forall fun k => ?_
  refine le_of_tendsto_of_tendsto'
    (meshEnergy_pointwise (B := B) (fun i => scaled_lip (hu i)) (scaled_lip hf)
      (fun x => (ht x).const_mul c) k) hr fun i => ?_
  apply (meshEnergy_le (scaled_lip (hu i)).lipschitzOnWith k).trans
  apply (shell_energy (scaled_lip (hu i)) (hR i).1 (hR i).2).trans
  apply add_le_add_left
  rw [dirichlet_scaled]
  exact mul_le_mul_of_nonneg_left (he i) (sq_nonneg _)

end Neumann
