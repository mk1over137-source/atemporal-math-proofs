module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BoundarySlope

@[expose] public section

/-!
# Uniform linear approximation at a moving pole

For pairs at least b apart, the local background avoids both singularities
on a common neighbourhood. Compactness gives a single derivative bound and
a single modulus of continuity for all these pairs.
-/

open Metric Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B : ℝ}

private theorem field_continuous {v w x : V} (hv : ‖v‖ < B) (hw : ‖w‖ < B)
    (hx : ‖x‖ < B) (hne : x ≠ w) :
    ContinuousAt (fun p : (V × V) × V => fderiv ℝ (smoothPart B p.1.1 p.1.2) p.2)
      ((v,w),x) := by
  have hc : ContDiffAt ℝ 1 (Function.uncurry
      (fun p : (V × V) × V => smoothPart B p.1.1 p.1.2)) (((v,w),x),x) :=
    (part_joint hv hw hx hne).comp (((v,w),x),x)
      (f := fun p : ((V × V) × V) × V => (p.1.1,p.2)) (by fun_prop)
  exact (hc.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by norm_num)).continuousAt

/-- Uniform in both centers. The vector is the negative background gradient. -/
theorem uniform_field (hb : 0 < b) (hbB : b < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ η : ℝ, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ v w : V, ‖v‖ ≤ b → ‖w‖ ≤ b → b ≤ dist v w →
      ∃ a : V, ‖a‖ = fieldSize B v w ∧ ‖a‖ ≤ M ∧ ∀ x : V, ‖x‖ < h →
        |smoothPart B v w (x+v) - smoothPart B v w v + ⟪a,x⟫| ≤ η*h := by
  let F := fun p : (V × V) × V => fderiv ℝ (smoothPart B p.1.1 p.1.2) p.2
  let S := ((closedBall (0:V) b ×ˢ closedBall (0:V) b) ×ˢ closedBall (0:V) ((b+B)/2)) ∩
    {p : (V × V) × V | b/2 ≤ dist p.2 p.1.2}
  have hc : IsCompact S := (((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hf : ContinuousOn F S := by
    rintro ⟨⟨v,w⟩,z⟩ ⟨⟨⟨hv,hw⟩,hz⟩,hd⟩
    have hv' := (mem_closedBall_zero_iff.mp hv).trans_lt hbB
    have hw' := (mem_closedBall_zero_iff.mp hw).trans_lt hbB
    have hz' : ‖z‖ < B := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    exact (field_continuous hv' hw' hz'
      (dist_pos.mp ((half_pos hb).trans_le hd))).continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) η hη
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (half_pos hb),
    Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hbB))] with h hh hb' hB'
  intro v w hv hw hd
  have hmem (z : V) (hz : z ∈ ball v h) : ((v,w),z) ∈ S := by
    have hvz := mem_ball.mp hz
    have hzn : ‖z‖ ≤ (b+B)/2 := by
      rw [dist_eq_norm] at hvz
      linarith [norm_sub_norm_le z v, hB'.2]
    have hzw : b/2 ≤ dist z w := by
      linarith [dist_triangle v z w,dist_comm v z,hb'.2]
    exact ⟨⟨⟨mem_closedBall_zero_iff.mpr hv,mem_closedBall_zero_iff.mpr hw⟩,
      mem_closedBall_zero_iff.mpr hzn⟩,hzw⟩
  let A := fderiv ℝ (smoothPart B v w) v
  let a := -(InnerProductSpace.toDual ℝ V).symm A
  have ha : ‖a‖ = fieldSize B v w := by simp [a,A,fieldSize]
  have hvh := mem_ball_self (x := v) hh.1
  refine ⟨a,ha,ha.le.trans ((hM _ (hmem v hvh)).trans (le_max_right _ _)),?_⟩
  intro x hx
  have hdiff (z : V) (hz : z ∈ ball v h) : DifferentiableAt ℝ (smoothPart B v w) z := by
    have hs := hmem z hz
    have hzn : ‖z‖ < B := (mem_closedBall_zero_iff.mp hs.1.2).trans_lt (by linarith)
    have hzw : z ≠ w := dist_pos.mp ((half_pos hb).trans_le hs.2)
    exact ((part_joint (hv.trans_lt hbB) (hw.trans_lt hbB) hzn hzw).comp z
      (f := fun y : V => ((v,w), y)) (by fun_prop)).differentiableAt (by norm_num)
  have hder (z : V) (hz : z ∈ ball v h) : ‖fderiv ℝ (smoothPart B v w) z - A‖ ≤ η := by
    have hp : dist ((v,w),z) ((v,w),v) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hδ) ((mem_ball.mp hz).trans hh.2)
    have hl := hclose _ (hmem z hz) _ (hmem v hvh) hp
    rw [dist_eq_norm] at hl
    exact hl.le
  have hxv : x+v ∈ ball v h := by simpa [mem_ball,dist_eq_norm] using hx
  have hu := (convex_ball v h).norm_image_sub_le_of_norm_fderiv_le' hdiff hder hvh hxv
  rw [add_sub_cancel_right, Real.norm_eq_abs] at hu
  rw [show ⟪a,x⟫ = -(A x) by simp [a,InnerProductSpace.toDual_symm_apply], ← sub_eq_add_neg]
  exact hu.trans (mul_le_mul_of_nonneg_left hx.le hη.le)

end Neumann
