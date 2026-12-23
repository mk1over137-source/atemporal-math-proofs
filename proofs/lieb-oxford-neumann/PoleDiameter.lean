module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Polarize
public import PoleRigid

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b : ℝ} {v w e : V} {f : V → ℝ}

/-- Equality in the diameter bound forces both observations to lie on
the sphere at antipodal points. -/
theorem diameter_poles (hf : LipschitzWith 1 f) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hd : f v - f w = 2*b) : ‖v‖ = b ∧ ‖w‖ = b ∧ w = -v := by
  have h := hf.dist_le_mul v w
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at h
  have hl := (le_abs_self _).trans h
  have hu := norm_sub_le v w
  have hv' : ‖v‖ = b := by linarith
  have hw' : ‖w‖ = b := by linarith
  have hd' : ‖v-w‖ = 2*b := by linarith
  have hz : ‖v+w‖^2 = 0 := by
    have hp := norm_add_sq_real v w
    have hm := norm_sub_sq_real v w
    rw [hv',hw'] at hp
    rw [hv',hw',hd'] at hm
    nlinarith only [hp,hm]
  exact ⟨hv',hw', eq_neg_of_add_eq_zero_left
    (show w + v = 0 by rw [add_comm]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz))⟩

/-- At the full gap an additive shift suffices after angular reduction.
There is no energy loss, and the origin has exactly the midpoint value. -/
theorem diameter_reduction (hb : 0 < b) (he : ‖e‖ = 1) (hf : LipschitzWith 1 f)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = 2*b) (B : ℝ) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ g 0 = 0 ∧
      g (b • e) = b ∧ g ((-b) • e) = -b ∧ dirichlet B g = dirichlet B f := by
  obtain ⟨hr,ht,_⟩ := diameter_poles hf hv hw hd
  obtain ⟨g,hg,hp,hm,hi⟩ := angular_polarization he hf v w B
  rw [hr] at hp
  rw [ht] at hm
  have ha := hg.dist_le_mul (b • e) 0
  have hc := hg.dist_le_mul ((-b) • e) 0
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, dist_zero_right, norm_smul, norm_neg,
    he, mul_one, Real.norm_of_nonneg hb.le, abs_le] at ha hc
  refine ⟨fun x => g x - g 0, ?_, sub_self _, by linarith, by linarith,
    (shift_energy B g (g 0)).trans hi⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_sub_right] using hg.dist_le_mul x y

theorem diameter_realizesMinimum (hb : 0 < b) (hbB : b < B) (he : ‖e‖ = 1) :
    realizesMinimum b B (2*b) (b • e) ((-b) • e) := by
  obtain ⟨f,v,w,hf,_,hv,hw,hd,hmin⟩ := gapMinimum_mem (hb.trans hbB)
    (show 0 < 2*b by positivity) le_rfl
  obtain ⟨g,hg,hz,hp,hm,hi⟩ := diameter_reduction hb he hf hv hw hd B
  exact ⟨g,hg,hz,by rw [hp,hm]; ring,hi.trans hmin.symm⟩

/-- One program per mesh at any chosen diameter computes the full-gap optimum. -/
theorem diameter_pinned_limit (hb : 0 < b) (hbB : b < B) (he : ‖e‖ = 1)
    (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => (2*b)^3 / sInf (pinnedCosts (D n) (b • e) ((-b) • e) (2*b)))
      atTop (𝓝 (gapEnvelope b B (2*b))) := by
  refine pinned_limit hb hbB (by positivity) le_rfl ?_ ?_
    (diameter_realizesMinimum hb hbB he) D
  · simp [norm_smul, he, Real.norm_of_nonneg hb.le]
  · simp [norm_smul, he, Real.norm_of_nonneg hb.le]

end Neumann
