module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinRecover

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

variable {x y : V} {Ω : Set V}

/-- On a smaller ball, any essential bound on the derivative is
a Lipschitz bound. The original Lipschitz bound may be much larger. -/
theorem weakMin_local_slope {a C : ℝ} (hf : LipschitzWith L f)
    (hy : y ∈ ball x (a/2))
    (hb : ∀ᵐ z ∂volume.restrict (ball x a), ‖fderiv ℝ f z‖ ≤ C) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  have ha : 0 < a/2 := lt_of_le_of_lt dist_nonneg (mem_ball.mp hy)
  have hl (w : V) : Tendsto (fun i => ballSmooth (step i) f w) atTop (𝓝 (f w)) :=
    ballSmooth_point hf w step_pos step_tendsto
  apply le_of_tendsto ((hl y).sub (hl x)).norm
  filter_upwards [step_tendsto.eventually (gt_mem_nhds ha)] with i hi
  refine (convex_ball x (a/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (ballSmooth_gradient hf (step_pos i) z).hasFDerivWithinAt)
    ?_ (mem_ball_self ha) hy
  intro z hz
  have hm : 0 < volume.real (ball (0:V) (step i)) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:V) (step_pos i)).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm]
  have hj : IntegrableOn (fun _ : V => C) (ball 0 (step i)) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (norm_integral_le_of_norm_le hj ?_).trans_eq ?_
  · have he := (ae_restrict_iff' measurableSet_ball).mp hb
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
      ((measurePreserving_add_left volume z).quasiMeasurePreserving.ae he)] with t ht ht'
    apply ht'
    apply mem_ball.mpr
    apply (dist_triangle (z+t) z x).trans_lt
    rw [add_comm z t,dist_add_self_left]
    linarith only [mem_ball_zero_iff.mp ht, hi, mem_ball.mp hz]
  · rw [setIntegral_const,smul_eq_mul]

/-- Agreement almost everywhere with a derivative field continuous
at the base point suffices for classical differentiability there. -/
theorem weakMin_hasFDerivAt {A : V → V →L[ℝ] ℝ} (hf : LipschitzWith L f)
    (hΩ : Ω ∈ 𝓝 x) (hc : ContinuousAt A x) (he : fderiv ℝ f =ᵐ[volume.restrict Ω] A) :
    HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro C hC
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hΩ (hc.tendsto (ball_mem_nhds (A x) hC)))
  let g := f - ⇑(A x)
  have hg : LipschitzWith (L+‖A x‖₊) g := hf.sub (A x).lipschitzWith
  have hb : ∀ᵐ z ∂volume.restrict (ball x a), ‖fderiv ℝ g z‖ ≤ C := by
    have hsub : ball x a ⊆ Ω := fun _ hz => (hs hz).1
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hsub he, ae_restrict_of_ae hf.ae_differentiableAt]
      with z hz hez hd
    rw [show g = f - ⇑(A x) by rfl, fderiv_sub hd (A x).differentiableAt,
      (A x).fderiv, hez, ← dist_eq_norm]
    exact (mem_ball.mp (hs hz).2).le
  filter_upwards [ball_mem_nhds x (half_pos ha)] with y hy
  have hj := weakMin_local_slope hg hy hb
  have heq : f y - f x - A x (y-x) = g y - g x := by
    rw [map_sub]
    simp only [g,Pi.sub_apply]
    ring
  rw [heq]
  exact hj

theorem weakMin_hasGradientAt {P : V → V} (hf : LipschitzWith L f)
    (hΩ : Ω ∈ 𝓝 x) (hc : ContinuousAt P x) (he : gradient f =ᵐ[volume.restrict Ω] P) :
    HasGradientAt f (P x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine weakMin_hasFDerivAt (A := fun y => InnerProductSpace.toDual ℝ V (P y))
    hf hΩ ((InnerProductSpace.toDual ℝ V).continuous.continuousAt.comp hc) ?_
  filter_upwards [he] with z hz
  rw [← hz,gradient,LinearIsometryEquiv.apply_symm_apply]

end Neumann
