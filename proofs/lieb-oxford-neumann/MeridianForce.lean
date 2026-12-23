module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianMaximum

@[expose] public section

/-!
# Signed axial tractions on the two inner spheres

The common azimuthal factor 2π is omitted. Both tractions use the same
positive axial direction. Moving the lower center outward reverses its
sign in the first variation.
-/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Neumann
namespace MeridianData
variable {B r t δ c : ℝ} (D : MeridianData B r t δ)

/-- Axial traction per unit height on the inner sphere, omitting the factor 2π. -/
def tractionDensity (c z : ℝ) : ℝ :=
  let p := meridianArc c δ z
  (z-c) * (D.A p * (D.U p ^ 2 + D.W p ^ 2) - D.F p)

/-- Integrability of the traction density over the full height of the inner sphere. -/
def integrable (c : ℝ) : Prop :=
  IntervalIntegrable (D.tractionDensity c) volume (c-δ) (c+δ)

/-- Integral of the axial traction density over the height of the inner sphere. -/
def traction (c : ℝ) : ℝ :=
  ∫ z in (c-δ)..(c+δ), D.tractionDensity c z

/-- Both centers use increasing height on the arc. -/
theorem traction_eq (hc : c = r ∨ c = -t) (hi : D.integrable c) :
    D.traction c = D.P (0,c+δ) - D.P (0,c-δ) := by
  have hcont := D.continuous.comp (meridianArc_continuous c δ).continuousOn (D.inner_arc hc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show c-δ ≤ c+δ by linarith [D.hδ]) hcont
    (f' := D.tractionDensity c) (fun _ hz => D.inner_deriv hc hz) hi
  simpa only [traction, Function.comp_apply, meridianArc_right, meridianArc_left] using h

theorem upper_force (hi : D.integrable r) : D.traction r < 0 := by
  rw [D.traction_eq (Or.inl rfl) hi]
  exact sub_neg.mpr ((le_max_left D.N D.S).trans_lt D.middle_gt)

theorem lower_force (hi : D.integrable (-t)) : 0 < D.traction (-t) := by
  rw [D.traction_eq (Or.inr rfl) hi, D.middle_eq]
  exact sub_pos.mpr ((le_max_right D.N D.S).trans_lt D.middle_gt)

end MeridianData

/-- A negative first variation contradicts minimality even when only
positive perturbations are admissible. -/
theorem outward_blocked {j : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt j d 0) (hn : d < 0)
    (hmin : ∀ᶠ z in 𝓝[>] (0:ℝ), j 0 ≤ j z) : False := by
  apply hn.not_ge
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hmin, self_mem_nhdsWithin] with z hz hp
  change 0 < z at hp
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hz)

end Neumann
