module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FiniteCells
public import FiniteEnergy

@[expose] public section

/-!
# A finite program for a prescribed positive gap

There is one real unknown per distinct node, shared by coincident samples.
A feasible assignment is tested only on the nodes. The proof extends it by
the real McShane theorem to compare its cost with the continuum energy.
-/

open Metric Set MeasureTheory
open scoped Classical
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {b B s c : ℝ} {n : ℕ} {f : V → ℝ}

private theorem unit_lip_dist (hf : LipschitzWith 1 f) (x y : V) :
    |f x - f y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y

/-- Each of three squared one-step slopes has Lipschitz constant at most
four divided by the step. -/
theorem pointCost_lip (hf : LipschitzWith 1 f) (n : ℕ) (x y : V) :
    |pointCost n f x - pointCost n f y| ≤ 12 / step n * dist x y := by
  let q := fun (z : V) (i : Fin 3) => (f (z + step n • e i) - f z) / step n
  have hp := step_pos n
  have hq (z : V) (i : Fin 3) : |q z i| ≤ 1 := by
    unfold q
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    simpa only [dist_self_add_left, norm_smul, Real.norm_of_nonneg hp.le,
      OrthonormalBasis.norm_eq_one, mul_one] using unit_lip_dist hf (z + step n • e i) z
  have hd (i : Fin 3) : |q x i - q y i| ≤ (dist x y + dist x y) / step n := by
    unfold q
    rw [← sub_div, abs_div, abs_of_pos hp, sub_sub_sub_comm]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (abs_sub ..).trans (add_le_add ?_ (unit_lip_dist hf _ _))
    simpa only [dist_add_right] using unit_lip_dist hf (x + step n • e i) (y + step n • e i)
  unfold pointCost
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, (1 + 1) * ((dist x y + dist x y) / step n) := by
      apply Finset.sum_le_sum
      intro i _
      change |(q x i)^2 - (q y i)^2| ≤ _
      rw [sq_sub_sq, abs_mul]
      exact mul_le_mul ((abs_add_le ..).trans (add_le_add (hq x i) (hq y i))) (hd i)
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

theorem finiteData_exists (b B : ℝ) (n : ℕ) : Nonempty (FiniteData b B n) := by
  have hp := pow_pos (step_pos n) 2
  obtain ⟨P⟩ := ballRule_exists b hp
  obtain ⟨M⟩ := ballRule_exists (B-step n) hp
  exact ⟨⟨P,M⟩⟩

private theorem pole_node (D : FiniteData b B n) {x : V} (hx : x ∈ D.poles.pts) :
    x ∈ D.nodes := by simp [FiniteData.nodes,hx]

private theorem evalCost_congr (D : FiniteData b B n) {g : V → ℝ}
    (h : EqOn f g (D.nodes : Set V)) : D.evalCost f = D.evalCost g := by
  refine Finset.sum_congr rfl fun x hx => congrArg (D.mesh.weight x * ·) ?_
  have hm : x ∈ D.nodes := by simp [FiniteData.nodes,hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : x + step n • e i ∈ D.nodes :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩))
  rw [h hm,h hs]

/-- The quadrature error shrinks at the step rate since the cell radius
is the square of the step. -/
theorem program_error (D : FiniteData b B n) (hB : 0 < B) (hf : LipschitzWith 1 f) :
    |D.evalCost f - meshEnergy B n f| ≤ 12 * B^3 * step n := by
  have hp := step_pos n
  refine (D.mesh.accuracy (pointCost n f) (K := 12 / step n) (by positivity)
    (fun x _ y _ => pointCost_lip hf n x y)).trans ?_
  have hr : max (B-step n) 0 ≤ B := max_le (sub_le_self _ hp.le) hB.le
  calc
    _ ≤ B^3 * (12 / step n) * (step n)^2 := by gcongr
    _ = _ := by field_simp

theorem program_nonneg {D : FiniteData b B n} (hc : c ∈ programCosts D s) : 0 ≤ c := by
  obtain ⟨a,_,_,_,rfl⟩ := hc
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (D.mesh.weight_nonneg x) (pointCost_nonneg ..)

theorem program_lower {D : FiniteData b B n} (hB : 0 < B) (hc : c ∈ programCosts D s) :
    ∃ (f : V → ℝ) (u v : V), LipschitzWith 1 f ∧ f 0 = 0 ∧ ‖u‖ ≤ b ∧ ‖v‖ ≤ b ∧
      |f u - f v - s| ≤ 2*(step n)^2 ∧ meshEnergy B n f ≤ c + 12*B^3*step n := by
  obtain ⟨a,ha,h0,⟨u,hu,v,hv,he⟩,rfl⟩ := hc
  obtain ⟨g,hg,hag⟩ := ha.extend_real
  refine ⟨g,u,v,hg,?_,mem_closedBall_zero_iff.mp (D.poles.pts_subset hu),
    mem_closedBall_zero_iff.mp (D.poles.pts_subset hv),?_,?_⟩
  · exact (hag (show (0:V) ∈ D.nodes by simp [FiniteData.nodes])).symm.trans h0
  · rw [← hag (pole_node D hu), ← hag (pole_node D hv)]
    exact he
  · rw [evalCost_congr D hag]
    linarith [(abs_le.mp (program_error D hB hg)).1]

theorem program_upper (D : FiniteData b B n) (hB : 0 < B) {u v : V}
    (hf : LipschitzWith 1 f) (h0 : f 0 = 0) (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b)
    (he : f u - f v = s) : ∃ c ∈ programCosts D s, c ≤ dirichlet B f + 12*B^3*step n := by
  let a := fun x : ↥D.nodes => f x
  have hr : EqOn (D.read a) f (D.nodes : Set V) := by
    intro x hx
    exact dite_eq_left (show x ∈ D.nodes from hx)
  refine ⟨D.evalCost f, ⟨a,?_,?_,?_,evalCost_congr D hr⟩,?_⟩
  · intro x hx y hy
    rw [hr hx,hr hy]
    exact hf x y
  · exact (hr (show (0:V) ∈ D.nodes by simp [FiniteData.nodes])).trans h0
  · obtain ⟨p,hp,hup⟩ := D.poles.cover u (mem_closedBall_zero_iff.mpr hu)
    obtain ⟨q,hq,hvq⟩ := D.poles.cover v (mem_closedBall_zero_iff.mpr hv)
    refine ⟨p,hp,q,hq,?_⟩
    rw [hr (pole_node D hp),hr (pole_node D hq),← he,abs_sub_comm,sub_sub_sub_comm,two_mul]
    exact (abs_sub ..).trans (add_le_add ((unit_lip_dist hf u p).trans hup)
      ((unit_lip_dist hf v q).trans hvq))
  · linarith [(abs_le.mp (program_error D hB hf)).2,
      meshEnergy_le (B := B) hf.lipschitzOnWith n]

end Neumann
