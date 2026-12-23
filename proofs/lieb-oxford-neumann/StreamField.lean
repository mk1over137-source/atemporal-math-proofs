module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import StreamFlux

@[expose] public section

/-!
# Constructing the stress potential for a classical solution

The meridian components have ambient C¹ extensions. Their curl and
weighted divergence equations are required only on the closed meridian.
The potential and its differential follow from these assumptions.
-/

open Metric Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

/-- C¹ meridian components satisfying the curl, flux and boundary conditions. -/
structure StreamField (B r t δ : ℝ) (n : ℕ) where
  hr : 0 ≤ r
  ht : 0 ≤ t
  hδ : 0 < δ
  hrB : r+δ < B
  htB : t+δ < B
  hsep : 2*δ < r+t
  /-- Radial gradient component extended to the meridian plane. -/
  U : H → ℝ
  /-- Axial gradient component extended to the meridian plane. -/
  W : H → ℝ
  hU : ContDiff ℝ 1 U
  hW : ContDiff ℝ 1 W
  curl : ∀ p ∈ meridianSet B r t δ, streamZ U p = streamR W p
  div : ∀ p ∈ meridianSet B r t δ,
    streamR (streamY n U W) p + streamZ (streamV n U W) p = 0
  nonvanishing : ∀ x ∈ meridianSet B r t δ, 0 < x.1 →
    δ^2 < meridianSq r x → δ^2 < meridianSq (-t) x → 0 < (U x)^2 + (W x)^2
  outer : ∀ x ∈ meridianSet B r t δ, meridianSq 0 x = B^2 →
    x.1 * U x + x.2 * W x = 0
  inner : ∀ c, c = r ∨ c = -t → ∀ x ∈ meridianSet B r t δ, meridianSq c x = δ^2 →
    x.1 * W x = (x.2-c) * U x

namespace StreamField
variable {B r t δ : ℝ} {n : ℕ} (M : StreamField B r t δ n)

theorem potential :
    ∃ P : H → ℝ, ∀ p ∈ meridianSet B r t δ, HasFDerivAt P
      (meridianStress p.1 (meridianLaw n (M.U p,M.W p))
        (meridianFactor n (M.U p,M.W p)) (M.U p) (M.W p)) p := by
  have hU := M.hU.continuous
  have hW := M.hW.continuous
  obtain ⟨hY,hV⟩ := stream_flux_smooth n M.hU M.hW
  have hA : Continuous (streamA n M.U M.W) :=
    (continuous_fst.mul ((meridianLaw_smooth n).continuous.comp (hU.prodMk hW))).sub
      (hV.continuous.mul hW)
  have hE : Continuous (streamE n M.U M.W) := hY.continuous.mul hW
  have hz (f : H → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (streamZ f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hC : Continuous (streamC n M.U M.W) :=
    (hY.continuous.mul (hz _ M.hU)).sub ((hz _ hV).mul hW)
  obtain ⟨P,hP⟩ := exists_meridian_primitive (B := B) (r := r) (t := t) (δ := δ)
    hA hE hC (fun s z => streamA_deriv n M.hU M.hW (s,z))
    (fun p hp => streamE_deriv M.hU M.hW p (M.curl p hp) (M.div p hp))
  refine ⟨P, fun p hp => (hP p hp).congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro q
  simp [streamA,streamE,streamY,streamV,streamR,streamZ,meridianLaw_fderiv,
    meridianStress_apply]
  ring

/-- Meridian field obtained by choosing a potential for the weighted axial stress. -/
def field : MeridianField B r t δ n where
  hr := M.hr
  ht := M.ht
  hδ := M.hδ
  hrB := M.hrB
  htB := M.htB
  hsep := M.hsep
  P := M.potential.choose
  U := M.U
  W := M.W
  hU := M.hU.continuous.continuousOn
  hW := M.hW.continuous.continuousOn
  stress x hx := (M.potential.choose_spec x hx).hasFDerivWithinAt
  nonvanishing := M.nonvanishing
  outer := M.outer
  inner := M.inner

end StreamField
end Neumann
