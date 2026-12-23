module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiPolyFlag
public import LiPolyDisjointBase

@[expose] public section

/-!
For a fixed ordered triple of constraints the nearest-point conditions and the dimension bound
determine at most one spatial flag.
-/

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

variable {ι : Type} {u : ι → R3} {b : ι → ℝ}

/-- The set of spatial triples admitting a flag, with repeated representations identified. -/
def flags (u : ι → R3) (b : ι → ℝ) : Set (R3 × R3 × R3) :=
  {v | ∃ i j k, Flag u b v.1 v.2.1 v.2.2 i j k}

/-- Three successive active constraints uniquely determine their common
point. If another point on all three were present, its offset
would complete a linearly independent family of four vectors in R³. -/
theorem flag_vertex_unique {p q r r' : R3} {i j k : ι}
    (h : Flag u b p q r i j k)
    (hi : ⟪r',u i⟫ = b i) (hj : ⟪r',u j⟫ = b j) (hk : ⟪r',u k⟫ = b k) :
    r = r' := by
  by_contra hne
  have hlin : LinearIndependent ℝ ![p, q-p, r-q, r'-r] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg a
    rw [Fin.sum_univ_four] at hg
    change g 0 • p + g 1 • (q-p) + g 2 • (r-q) + g 3 • (r'-r) = 0 at hg
    have h0 : g 0 = 0 := by
      have e := congrArg (fun v : R3 => ⟪v,u i⟫) hg
      simp only [inner_add_left,real_inner_smul_left,inner_sub_left,h.pi,h.qi,h.ri,hi,
        sub_self,mul_zero,add_zero,inner_zero_left] at e
      exact (mul_eq_zero.mp e).resolve_right h.si.ne'
    rw [h0,zero_smul,zero_add] at hg
    have h1 : g 1 = 0 := by
      have e := congrArg (fun v : R3 => ⟪v,u j⟫) hg
      simp only [inner_add_left,real_inner_smul_left,inner_sub_left,h.qj,h.rj,hj,
        sub_self,mul_zero,add_zero,inner_zero_left] at e
      exact (mul_eq_zero.mp e).resolve_right (sub_pos.mpr h.sj).ne'
    rw [h1,zero_smul,zero_add] at hg
    have h2 : g 2 = 0 := by
      have e := congrArg (fun v : R3 => ⟪v,u k⟫) hg
      simp only [inner_add_left,real_inner_smul_left,inner_sub_left,h.rk,hk,
        sub_self,mul_zero,add_zero,inner_zero_left] at e
      exact (mul_eq_zero.mp e).resolve_right (sub_pos.mpr h.sk).ne'
    rw [h2,zero_smul,zero_add] at hg
    have h3 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    fin_cases a <;> assumption
  have hc := hlin.fintype_card_le_finrank
  simp [LiebOxford.R3] at hc

/-- Two flags with the same ordered constraint indices have identical spatial points. -/
theorem flag_of_indices_unique {p q r p' q' r' : R3} {i j k : ι}
    (h : Flag u b p q r i j k) (g : Flag u b p' q' r' i j k) :
    (p,q,r) = (p',q',r') := by
  have hp := projection_unique (h.pmin p' g.mp g.pi) (g.pmin p h.mp h.pi)
  have hq := projection_unique (h.qmin q' g.mq g.qi g.qj) (g.qmin q h.mq h.qi h.qj)
  rw [hp,hq,flag_vertex_unique h g.ri g.rj g.rk]

/-- Finitely many constraints give only finitely many spatial flags. -/
theorem flags_finite [Fintype ι] (u : ι → R3) (b : ι → ℝ) : (flags u b).Finite := by
  let S := fun i j k : ι => {v : R3 × R3 × R3 | Flag u b v.1 v.2.1 v.2.2 i j k}
  have h (i j k : ι) : (S i j k).Subsingleton :=
    fun _ ha _ hb => flag_of_indices_unique ha hb
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun k => (h i j k).finite).subset ?_
  rintro v ⟨i,j,k,hv⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,hv⟩⟩⟩

end YongLi
