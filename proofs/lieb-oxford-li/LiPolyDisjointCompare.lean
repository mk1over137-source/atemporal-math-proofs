module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiPolyDisjointBase

@[expose] public section

/-!
Compare two positive representations of the same point by applying the defining linear
functionals successively along a flag.
-/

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

/-- Compare the total coefficients. Equality forces all three competing points onto the first
plane. -/
theorem flag_first (h : Flag u b p q r i j k) (h' : Flag u b p' q' r' i' j' k')
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E)
    (he : a • p + d • q + e • r = A • p' + D • q' + E • r') :
    a+d+e ≤ A+D+E ∧ (a+d+e = A+D+E →
      ⟪p',u i⟫ = b i ∧ ⟪q',u i⟫ = b i ∧ ⟪r',u i⟫ = b i) := by
  have hu := congrArg (fun x : R3 => ⟪x,u i⟫) he
  simp only [inner_add_left,real_inner_smul_left,h.pi,h.qi,h.ri] at hu
  have ht := mul_le_mul_of_nonneg_left (h'.mp i) hA.le
  have hv := mul_le_mul_of_nonneg_left (h'.mq i) hD.le
  have hw := mul_le_mul_of_nonneg_left (h'.mr i) hE.le
  constructor
  · apply le_of_mul_le_mul_right _ h.si
    linarith only [ht,hv,hw,hu]
  intro hs
  have hh := congrArg (fun z : ℝ => z*b i) hs
  exact ⟨mul_left_cancel₀ hA.ne' (by linarith only [ht,hv,hw,hu,hh]),
    mul_left_cancel₀ hD.ne' (by linarith only [ht,hv,hw,hu,hh]),
    mul_left_cancel₀ hE.ne' (by linarith only [ht,hv,hw,hu,hh])⟩

/-- After identifying the first point, compare the last two coefficients and detect equality
on the second plane. -/
theorem flag_second (h : Flag u b p q r i j k) (h' : Flag u b p q' r' i' j' k')
    (hD : 0 < D) (hE : 0 < E) (hs : a+d+e = A+D+E)
    (he : a • p + d • q + e • r = A • p + D • q' + E • r') :
    d+e ≤ D+E ∧ (d+e = D+E → ⟪q',u j⟫ = b j ∧ ⟪r',u j⟫ = b j) := by
  have hu := congrArg (fun x : R3 => ⟪x,u j⟫) he
  simp only [inner_add_left,real_inner_smul_left,h.qj,h.rj] at hu
  have hh := congrArg (fun z : ℝ => z*⟪p,u j⟫) hs
  have hv := mul_le_mul_of_nonneg_left (h'.mq j) hD.le
  have hw := mul_le_mul_of_nonneg_left (h'.mr j) hE.le
  constructor
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr h.sj)
    linarith only [hv,hw,hu,hh]
  intro hs'
  have ht := congrArg (fun z : ℝ => z*(b j - ⟪p,u j⟫)) hs'
  exact ⟨mul_left_cancel₀ hD.ne' (by linarith only [ht,hv,hw,hu,hh]),
    mul_left_cancel₀ hE.ne' (by linarith only [ht,hv,hw,hu,hh])⟩

/-- Once the first two points agree, the third plane compares the remaining coefficients. -/
theorem flag_third (h : Flag u b p q r i j k) (h' : Flag u b p q r' i' j' k')
    (hE : 0 < E) (hs : d+e = D+E)
    (he : d • q + e • r = D • q + E • r') : e ≤ E := by
  have hu := congrArg (fun x : R3 => ⟪x,u k⟫) he
  simp only [inner_add_left,real_inner_smul_left,h.rk] at hu
  have hh := congrArg (fun z : ℝ => z*⟪q,u k⟫) hs
  have hv := mul_le_mul_of_nonneg_left (h'.mr k) hE.le
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h.sk)
  linarith only [hv,hu,hh]

end YongLi
