module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import Mean

@[expose] public section

/-!
# Geometric calculation of the pair energy

Here the mutual interaction and regular correction are computed separately
as Euclidean three-dimensional averages. This does not depend on reciprocity.
-/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B h k : ℝ} {c v w : V₃}

theorem avg_exterior_shell (hh : 0 < h) (hk : 0 < k) (hd : h+k ≤ dist v w) :
    avg h v (fun x => shellNewton k ‖x-w‖) = 1 / dist v w := by
  have hg : h < ‖v-w‖ := by rw [← dist_eq_norm]; linarith
  rw [one_div, dist_eq_norm, ← avg_inv_dist hh hg]
  apply avg_congr
  intro x hx
  have hxw : k ≤ ‖x-w‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_left v w x, mem_ball.mp hx]
  exact (shellNewton_outside hk hxw).trans (one_div _)

private theorem avg_smeared (hh : 0 < h) (hc : ‖c‖ < B) (hv : ‖v‖ + h < B) :
    avg h v (smearedPotential B h c) =
    avg h v (fun x => shellNewton h ‖x-c‖) + regKernel B v c := by
  have hk : ContinuousOn (fun x => regKernel B x c) (closedBall v h) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    exact (regKernel_harmonic hc
      (by linarith [norm_sub_norm_le y v] : ‖y‖ ≤ B)).1.continuousAt.continuousWithinAt
  have hp : ContinuousOn (smearedPotential B h c) (closedBall v h) := by
    obtain ⟨_,hl⟩ := smeared_lipschitz hh hc
    apply hl.continuousOn.mono
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have hs : ContinuousOn (fun x => shellNewton h ‖x-c‖) (closedBall v h) := by
    simpa only [smearedPotential, add_sub_cancel_right] using hp.fun_sub hk
  exact (avg_add hs hk).trans (congrArg (_ + ·) (avg_regKernel hh hc hv))

theorem avg_dipole_center (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hd : 2*h ≤ dist v w) :
    avg h v (dipole B h v w) =
      4/(3*h) - 1/dist v w + (regKernel B v v - regKernel B v w) := by
  have hsub : closedBall v h ⊆ closedBall (0:V₃) B := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have hv' : ‖v‖ < B := by linarith
  have hw' : ‖w‖ < B := by linarith
  obtain ⟨_,hl⟩ := smeared_lipschitz hh hv'
  obtain ⟨_,hr⟩ := smeared_lipschitz hh hw'
  unfold dipole
  rw [avg_sub (hl.continuousOn.mono hsub) (hr.continuousOn.mono hsub),
    avg_smeared hh hv' hv, avg_smeared hh hw' hv, avg_shellNewton hh le_rfl,
    avg_exterior_shell hh hh (by linarith : h+h ≤ dist v w)]
  have hs : 2/h - 2*h/(3*h^2) = 4/(3*h) := by field_simp; ring
  rw [hs]
  ring

theorem avg_pair_direct (hh : 0 < h) (hv : ‖v‖+h < B) (hw : ‖w‖+h < B)
    (hd : 2*h ≤ dist v w) :
    avg h v (dipole B h v w) - avg h w (dipole B h v w) = interaction B h v w := by
  rw [avg_dipole_center hh hv hw hd, avg_dipole_swap B h h w v w,
    avg_dipole_center hh hw hv (by rwa [dist_comm]), dist_comm w v, interaction_eq hh hd,
    regularPair]
  ring

end Neumann
