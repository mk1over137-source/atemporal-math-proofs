module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiPolyDisjointCompare

@[expose] public section

/-! In the interiors the three barycentric partial sums are determined
successively by supporting planes. Their contact points are unique,
even for a redundant system of linear inequalities. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {ι : Type} {u : ι → R3} {b : ι → ℝ}
  {p q r p' q' r' : R3} {i j k i' j' k' : ι}
  {a d e A D E : ℝ}

/-- A point with strictly positive coefficients in two flags determines the same three spatial
points in both. -/
theorem flag_unique (h : Flag u b p q r i j k) (h' : Flag u b p' q' r' i' j' k')
    (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E)
    (hv : a • p + d • q + e • r = A • p' + D • q' + E • r') :
    (p,q,r) = (p',q',r') := by
  obtain ⟨h₁,f₁⟩ := flag_first h h' hA hD hE hv
  obtain ⟨h₂,f₂⟩ := flag_first h' h ha hd he hv.symm
  have hs := le_antisymm h₁ h₂
  obtain ⟨hp,hq,_⟩ := f₁ hs
  obtain ⟨hp',hq',_⟩ := f₂ hs.symm
  have ep : p = p' := projection_unique (h.pmin _ h'.mp hp) (h'.pmin _ h.mp hp')
  subst p'
  obtain ⟨h₃,f₃⟩ := flag_second h h' hD hE hs hv
  obtain ⟨h₄,f₄⟩ := flag_second h' h hd he hs.symm hv.symm
  have ht := le_antisymm h₃ h₄
  have eq : q = q' := projection_unique (h.qmin _ h'.mq hq (f₃ ht).1)
    (h'.qmin _ h.mq hq' (f₄ ht.symm).1)
  subst q'
  have ea : a = A := by linarith only [hs,ht]
  subst A
  rw [add_assoc,add_assoc,add_right_inj] at hv
  have ee := le_antisymm (flag_third h h' hE ht hv) (flag_third h' h he ht.symm hv.symm)
  have ed : d = D := by linarith only [ht,ee]
  subst D
  subst E
  rw [add_right_inj] at hv
  have er : r = r' := by
    have hr := congrArg (fun z : R3 => e⁻¹ • z) hv
    simpa [smul_smul,he.ne'] using hr
  rw [er]

/-- Distinct triples of flag points have simplices whose intersection has zero volume. -/
theorem flag_disjoint (h : Flag u b p q r i j k) (h' : Flag u b p' q' r' i' j' k')
    (hne : (p,q,r) ≠ (p',q',r')) :
    raw.space (flagSimplex p q r ∩ flagSimplex p' q' r') = 0 := by
  have ho : ∀ᵐ x ∂ν, x ∉ flagSimplex p q r ∩ flagSimplex p' q' r' := by
    filter_upwards [flag_positive p q r,flag_positive p' q' r'] with x hx hy
    rintro ⟨h1,h2⟩
    obtain ⟨a,d,e,ha,hd,he,hv⟩ := hx h1
    obtain ⟨A,D,E,hA,hD,hE,hv'⟩ := hy h2
    exact hne (flag_unique h h' ha hd he hA hD hE (hv.symm.trans hv'))
  simpa only [ae_iff,not_not,ofPred_mem_eq] using ho

end YongLi
