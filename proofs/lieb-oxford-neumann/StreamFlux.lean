module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import StreamPrimitive

@[expose] public section

/-!
# Horizontal and vertical derivatives of the weighted axial stress

The radial and vertical fluxes are weighted by distance to the axis.
Differentiating the energy rather than the scalar factor avoids division
by the gradient norm when that norm vanishes.
-/

open Metric Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

/-- Derivative in the radial coordinate of the meridian plane. -/
def streamR (f : H → ℝ) (p : H) : ℝ := fderiv ℝ f p (1,0)
/-- Derivative in the axial coordinate of the meridian plane. -/
def streamZ (f : H → ℝ) (p : H) : ℝ := fderiv ℝ f p (0,1)

/-- Radial flux multiplied by the distance to the axis. -/
def streamY (n : ℕ) (U W : H → ℝ) (p : H) : ℝ :=
  p.1 * streamR (meridianLaw n) (U p,W p)

/-- Axial flux multiplied by the distance to the axis. -/
def streamV (n : ℕ) (U W : H → ℝ) (p : H) : ℝ :=
  p.1 * streamZ (meridianLaw n) (U p,W p)

variable {n : ℕ} {U W f : H → ℝ}

theorem streamR_deriv (hf : ContDiff ℝ 1 f) (p : H) :
    HasDerivAt (fun s => f (s,p.2)) (streamR f p) p.1 := by
  have h : HasDerivAt (fun s => (s,p.2)) ((1,0) : H) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  exact ((hf.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1 h

theorem streamZ_deriv (hf : ContDiff ℝ 1 f) (p : H) :
    HasDerivAt (fun z => f (p.1,z)) (streamZ f p) p.2 := by
  have h : HasDerivAt (fun z => (p.1,z)) ((0,1) : H) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
  exact ((hf.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2 h

theorem stream_flux_smooth (n : ℕ) (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (streamY n U W) ∧ ContDiff ℝ 1 (streamV n U W) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (meridianLaw n)) :=
    (meridianLaw_smooth n).fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr (show (1:ℕ∞) + 1 ≤ ⊤ from le_top))
  have hc := hd.comp (hU.prodMk hW)
  exact ⟨contDiff_fst.mul (hc.clm_apply contDiff_const),
    contDiff_fst.mul (hc.clm_apply contDiff_const)⟩

/-- Radial coefficient of the weighted stress differential. -/
def streamA (n : ℕ) (U W : H → ℝ) (p : H) : ℝ :=
  p.1 * meridianLaw n (U p,W p) - streamV n U W p * W p

/-- Axial coefficient of the weighted stress differential. -/
def streamE (n : ℕ) (U W : H → ℝ) (p : H) : ℝ :=
  streamY n U W p * W p

/-- Mixed stress derivative shared by A and E under the curl and flux equations. -/
def streamC (n : ℕ) (U W : H → ℝ) (p : H) : ℝ :=
  streamY n U W p * streamZ U p - streamZ (streamV n U W) p * W p

theorem streamA_deriv (n : ℕ) (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (p : H) :
    HasDerivAt (fun z => streamA n U W (p.1,z)) (streamC n U W p) p.2 := by
  have hu := streamZ_deriv hU p
  have hw := streamZ_deriv hW p
  have hv := streamZ_deriv (stream_flux_smooth n hU hW).2 p
  have he := (((meridianLaw_smooth n).differentiable (by simp) (U p,W p)).hasFDerivAt.comp_hasDerivAt p.2 (hu.prodMk hw)).const_mul p.1
  refine (he.sub (hv.mul hw)).congr_deriv ?_
  dsimp only [streamC,streamY,streamV,streamR,streamZ]
  simp only [meridianLaw_fderiv]
  ring

theorem streamE_deriv (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 1 W) (p : H)
    (hcurl : streamZ U p = streamR W p)
    (hdiv : streamR (streamY n U W) p + streamZ (streamV n U W) p = 0) :
    HasDerivAt (fun s => streamE n U W (s,p.2)) (streamC n U W p) p.1 := by
  have hy := streamR_deriv (stream_flux_smooth n hU hW).1 p
  refine (hy.mul (streamR_deriv hW p)).congr_deriv ?_
  change streamR (streamY n U W) p * W p + streamY n U W p * streamR W p =
    streamC n U W p
  rw [streamC,hcurl,eq_neg_of_add_eq_zero_left hdiv]
  ring

end Neumann
