module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteGap

@[expose] public section

/-!
# Attainment of the finite program minimum

Anchoring the assignment at the origin bounds every coordinate by
the norm of its node. The approximate gap condition is a finite union
of closed conditions, one for each ordered pair of candidate poles.
-/

open Metric Set
open scoped Classical
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {b B s : ℝ} {n : ℕ}

private theorem node_continuous (D : FiniteData b B n) (x : V) :
    Continuous (fun a => D.read a x) := by
  by_cases hx : x ∈ D.nodes
  · simp only [FiniteData.read, dite_eq_left hx]
    exact continuous_apply _
  · simp only [FiniteData.read, dite_eq_right hx]
    exact continuous_const

/-- The costs form a compact set, even without assuming feasibility. -/
theorem programCosts_compact (D : FiniteData b B n) (s : ℝ) :
    IsCompact (programCosts D s) := by
  let K := {a : ↥D.nodes → ℝ | LipschitzOnWith 1 (D.read a) (D.nodes : Set V) ∧
    D.read a 0 = 0 ∧ (∃ u ∈ D.poles.pts, ∃ v ∈ D.poles.pts,
      |D.read a u - D.read a v - s| ≤ 2 * (step n)^2)}
  have hc : IsClosed K := by
    have hK : K =
        (⋂ x ∈ (D.nodes : Set V), ⋂ y ∈ (D.nodes : Set V),
          {a | dist (D.read a x) (D.read a y) ≤ dist x y}) ∩
        ({a | D.read a 0 = 0} ∩
          (⋃ u ∈ D.poles.pts, ⋃ v ∈ D.poles.pts,
            {a | |D.read a u - D.read a v - s| ≤ 2 * (step n)^2})) := by
      ext a
      simp [K, lipschitzOnWith_iff_dist_le_mul]
    rw [hK]
    refine IsClosed.inter ?_ ((isClosed_eq (node_continuous D 0) continuous_const).inter ?_)
    · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_le ((node_continuous D x).dist (node_continuous D y)) continuous_const
    · exact isClosed_biUnion_finset fun u _ => isClosed_biUnion_finset fun v _ =>
        isClosed_le (((node_continuous D u).sub (node_continuous D v)).sub
          continuous_const).abs continuous_const
  have hk : IsCompact K := by
    refine (isCompact_univ_pi fun x : ↥D.nodes =>
      isCompact_closedBall (0:ℝ) ‖(x : V)‖).of_isClosed_subset hc ?_
    intro a ha x _
    have h0 : (0:V) ∈ D.nodes := by simp [FiniteData.nodes]
    have hx : D.read a x = a x := dite_eq_left x.property
    exact mem_closedBall.mpr (by
      simpa [hx,ha.2.1] using ha.1.dist_le_mul x x.property 0 h0)
  have he : programCosts D s = (fun a => D.evalCost (D.read a)) '' K := by
    ext c
    simp only [programCosts, K, mem_ofPred_eq, mem_image, and_assoc]
  rw [he]
  apply hk.image
  unfold FiniteData.evalCost pointCost
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun i _ => ?_
  exact (((node_continuous D _).sub (node_continuous D x)).div_const _).pow 2

theorem finiteMinimum_mem (D : FiniteData b B n) (hB : 0 < B) (hs : 0 < s)
    (hsb : s ≤ 2*b) : finiteMinimum D s ∈ programCosts D s :=
  (programCosts_compact D s).sInf_mem (program_nonempty hB hs hsb D)

end Neumann
