module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianTransport

@[expose] public section

/-!
# Change of variables for a transported plate

The only seams of the radial cutoff are two spheres. At the first seam
the map is a rigid translation, and at the second it is the identity.
Consequently the seams and their images can be removed simultaneously.
-/

open Metric Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ c σ τ : ℝ} {e : V}
namespace MeridianData
variable (D : MeridianData B r t δ)

private def regularSet (e : V) (c : ℝ) : Set V :=
  ball (0 : V) B \ (sphere (c • e) (δ + D.width) ∪ sphere (c • e) (δ + 2*D.width))

private theorem regular_mem {x : V} :
    x ∈ D.regularSet e c ↔ x ∈ ball (0 : V) B ∧
      ‖x - c • e‖ ≠ δ + D.width ∧ ‖x - c • e‖ ≠ δ + 2*D.width := by
  simp only [regularSet,Set.mem_sdiff,mem_union,mem_sphere,dist_eq_norm,not_or]

private theorem regular_full (e : V) (c : ℝ) :
    D.regularSet e c =ᵐ[volume] ball (0 : V) B := by
  filter_upwards [off_sphere (c • e) (δ+D.width),off_sphere (c • e) (δ+2*D.width)]
    with x hx hy
  exact ⟨fun h => (D.regular_mem.mp h).1,fun h => D.regular_mem.mpr ⟨h,hx,hy⟩⟩

private theorem regular_image (he : ‖e‖ = 1) (hc : c = r ∨ c = -t)
    (hs : |σ| = 1) (ht : |τ| ≤ D.width / 2) :
    D.transport e c σ τ '' D.regularSet e c =ᵐ[volume] ball (0 : V) B := by
  filter_upwards [off_sphere (c • e + (τ*σ) • e) (δ+D.width),
    off_sphere (c • e) (δ+2*D.width)] with z hz hz'
  rw [← D.transport_ball he hc hs ht]
  constructor
  · exact fun h => image_mono (s := D.regularSet e c) sdiff_subset h
  · rintro ⟨x,hx,hxz⟩
    refine ⟨x,D.regular_mem.mpr ⟨hx,?_,?_⟩,hxz⟩
    · intro h
      apply hz
      have hw : dist x (c • e) = δ + D.width := by rwa [dist_eq_norm]
      rw [← hxz, transport, slide, D.cutoff_inner hw.le, mul_one, add_sub_add_right_eq_sub, h]
    · intro h
      apply hz'
      have hw : dist x (c • e) = δ + 2*D.width := by rwa [dist_eq_norm]
      rw [← hxz,D.transport_fixed e σ τ hw.ge,h]

theorem transport_integral (he : ‖e‖ = 1) (hc : c = r ∨ c = -t)
    (hs : |σ| = 1) (ht : |τ| ≤ D.width / 2)
    (hd : ∀ x : V, ‖x-c • e‖ ≠ δ+D.width → ‖x-c • e‖ ≠ δ+2*D.width →
      DifferentiableAt ℝ (D.transport e c σ τ) x)
    {g : V → ℝ} (hg : IntegrableOn g (ball (0:V) B)) :
    IntegrableOn (fun x => |(fderiv ℝ (D.transport e c σ τ) x).det| *
      g (D.transport e c σ τ x)) (ball (0:V) B) ∧
    (∫ x in ball (0:V) B, g x) = ∫ x in ball (0:V) B,
      |(fderiv ℝ (D.transport e c σ τ) x).det| * g (D.transport e c σ τ x) := by
  have hm : MeasurableSet (D.regularSet e c) :=
    measurableSet_ball.diff (isClosed_sphere.measurableSet.union isClosed_sphere.measurableSet)
  have hf : ∀ x ∈ D.regularSet e c, HasFDerivWithinAt (D.transport e c σ τ)
      (fderiv ℝ (D.transport e c σ τ) x) (D.regularSet e c) x := by
    intro x hx
    obtain ⟨_,h₁,h₂⟩ := D.regular_mem.mp hx
    exact (hd x h₁ h₂).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (D.transport e c σ τ) (D.regularSet e c) :=
    (D.transport_bijective he hs ht c).1.injOn
  have hs₁ := D.regular_full e c
  have hs₂ := D.regular_image he hc hs ht
  constructor
  · apply IntegrableOn.congr_set_ae _ hs₁.symm
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hf hi g).mp
      (hg.congr_set_ae hs₂)
  · exact (setIntegral_congr_set hs₂.symm).trans
      ((integral_image_eq_integral_abs_det_fderiv_smul volume hm hf hi g).trans
        (setIntegral_congr_set hs₁))

end MeridianData
end Neumann
