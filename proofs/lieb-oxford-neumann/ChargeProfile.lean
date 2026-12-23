module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import ChargeMass
public import Application
public import LO_C0_X_Stopping
public import LO_C0_Y_Helpers
public import LO_C0_Z_Deficit

@[expose] public section

/-!
# Charge estimates for the stopping radius used by Pálsson

The spatial measure in the existing Neumann proof agrees with the raw
chart in scatterer/lieb-oxford-lean-archive, v1.1. In particular there
is no rescaling of the gradient in converting between these formulas.
-/
open MeasureTheory Set Filter Metric
open scoped Gradient Topology
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.OneSided (bulkLaw)

noncomputable section
namespace Neumann.Endpoint
variable {h : R3 → ℝ} {C A : ℝ}

theorem charge_volume : packVolume = raw.space := by
  rw [C0.Y.raw_space_eq, C0.c_cubed]
  rfl

theorem charge_window (hm : 1 ≤ raw.mass h) : u ∈ Ioo 0 (raw.mass h) :=
  ⟨charge_u_mem.1,charge_u_mem.2.trans_le hm⟩

theorem charge_q (hm : 1 ≤ raw.mass h) :
    raw.q h u = fun x => (raw.r h u x)⁻¹ := by
  funext x
  exact ite_eq_left (charge_window hm)

theorem charge_radius_pos (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) (y : R3) :
    0 < raw.r h u y :=
  ((C0.X.l4 hh).2.2.1 u (charge_window hm) y).2.2.2.1

theorem charge_radius_smooth (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) :
    ContDiff ℝ 4 (raw.r h u) := by
  let D := {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)}
  have ho : IsOpen D := isOpen_Ioo.preimage continuous_fst
  rw [contDiff_iff_contDiffAt]
  intro x
  have hp : (u,x) ∈ D := charge_window hm
  exact ((C0.X.l4 hh).2.1.contDiffAt (ho.mem_nhds hp)).comp x
    ((contDiffAt_const (c:=u)).prodMk contDiffAt_id)

theorem charge_radius_lipschitz (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) :
    LipschitzWith 1 (raw.r h u) := by
  apply lipschitzWith_of_nnNorm_fderiv_le
    ((charge_radius_smooth hh hm).differentiable (by norm_num))
  intro x
  have hx : ‖gradient (raw.r h u) x‖ < 1 :=
    ((C0.X.l4 hh).2.2.1 u (charge_window hm) x).2.2.2.2.2.2.2.2.2.1
  rw [gradient,LinearIsometryEquiv.norm_map] at hx
  exact hx.le

theorem charge_ball_integral (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) (y : R3) :
    (∫ x in ball y (raw.r h u y), h x ∂raw.space) = u := by
  have he : raw.M h y (raw.r h u y) = u :=
    ((C0.X.l4 hh).2.2.1 u (charge_window hm) y).2.2.2.2.1
  change (∫ x in ball y (raw.r h u y), c^3*h x) = u at he
  rw [integral_const_mul] at he
  rw [C0.Y.raw_space_eq, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal C0.Y.c_cubed_pos.le, smul_eq_mul]
  exact he

theorem charge_ball_mass (hh : PositiveDensity h C A) (hm : 1 ≤ raw.mass h) (y : R3) :
    (raw.space.withDensity (fun x => ENNReal.ofReal (h x))).real
      (ball y (raw.r h u y)) = u := by
  rw [Measure.real,withDensity_apply _ measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (C0.Y.positiveDensity_integrable hh).integrableOn
      (ae_of_all _ (fun x => (hh.pos x).le)),
    charge_ball_integral hh hm, ENNReal.toReal_ofReal charge_u_mem.1.le]

/-- The deficit identity is an integral difference, with both terms integrable. -/
theorem charge_defect_identity (hh : PositiveDensity h C A) (h16 : L16Statement) :
    let f := fun t => (3/2 * (bulkLaw t + bulkLaw t^2)) *
      chargeDefect (raw.power h) (raw.B h) t
    IntegrableOn f (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, f t) =
      9/10 * raw.power h - 3/2 * ∫ t in Ioo (0:ℝ) 1, bulkTerm h t := by
  have he : (fun t => (3/2 * (bulkLaw t + bulkLaw t^2)) *
      chargeDefect (raw.power h) (raw.B h) t) =
      (fun t => (3/2 * raw.power h)*C0.Z.eulerWeight t - (3/2)*bulkTerm h t) := by
    funext t
    unfold chargeDefect C0.Z.eulerWeight bulkTerm
    ring
  have hi := C0.Z.eulerWeight_integrates.1.const_mul (3/2 * raw.power h)
  have hi' := (h16 hh).2.1.const_mul (3/2)
  dsimp only
  rw [he]
  refine ⟨hi.sub hi', ?_⟩
  rw [integral_sub hi hi', integral_const_mul, integral_const_mul, C0.Z.eulerWeight_integrates.2]
  ring

end Neumann.Endpoint
