module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import Quadratic

@[expose] public section

/-!
The stationary comparison and the repaired antipodal trial agree through
cubic order. The fourth-order remainder is bounded by polynomial identities
in h, without differentiating the supremum over functions.
-/
open Set Metric Filter
open scoped Topology Asymptotics
noncomputable section
namespace Neumann

/-- Polynomial factor left after extracting the fourth power of h in the cubic identity. -/
def residue (Q C h : ℝ) :=
  Q^4*(3264 + 2352*(Q*h) + 484*(Q*h)^2 + 33*(Q*h)^3)/4096 +
    C * cubicModel Q (gap Q h)

/-- The constant and the first three powers cancel identically. -/
theorem cubic_identity (Q C h : ℝ) :
    cubicModel Q (gap Q h) * (8+3*Q*h+C*h^4) - (4+Q*h)^3 =
      h^4 * residue Q C h := by
  unfold residue cubicModel gap
  ring

/-- One neighborhood controls the stationary expression and the repaired
trial. Only the two signs of the error needed for the squeeze are used. -/
theorem cubic_uniform (Q C : ℝ) :
    ∃ K > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      0 < 2+Q*h ∧
      cubicModel Q (gap Q h) - K*h^4 ≤ (gap Q h)^3/(cost Q h+C*h^7) ∧
      (4+Q*h)^3/(8+3*Q*h) ≤ cubicModel Q (gap Q h) + K*h^4 := by
  let K := 1 + |residue Q C 0| + |residue Q 0 0|
  have hk : 0 < K := by unfold K; positivity
  let S := {h : ℝ | 0 < 2+Q*h ∧ 1 < 8+3*Q*h+C*h^4 ∧
    1 < 8+3*Q*h ∧ residue Q C h < K ∧ -K < residue Q 0 h}
  have ho : IsOpen S := by
    unfold S residue cubicModel gap
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hz : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · unfold K
      linarith only [le_abs_self (residue Q C 0), abs_nonneg (residue Q 0 0)]
    · unfold K
      linarith only [neg_le_abs (residue Q 0 0), abs_nonneg (residue Q C 0)]
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨K,hk,δ,hδ,?_⟩
  intro h hh hd
  obtain ⟨hp,hc,hq,h1,h2⟩ := hs (show h ∈ ball (0 : ℝ) δ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]; exact hd)
  refine ⟨hp, ?_, ?_⟩
  · have hrat : (gap Q h)^3/(cost Q h+C*h^7) = (4+Q*h)^3/(8+3*Q*h+C*h^4) := by
      rw [show gap Q h = h*(4+Q*h) by unfold gap; ring,
        show cost Q h+C*h^7 = h^3*(8+3*Q*h+C*h^4) by unfold cost; ring, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 3 hh.ne')
    rw [hrat, le_div_iff₀ (zero_lt_one.trans hc)]
    have hle := mul_le_mul_of_nonneg_left
      (h1.le.trans (le_mul_of_one_le_right hk.le hc.le)) (show 0 ≤ h^4 by positivity)
    linarith only [hle, cubic_identity Q C h]
  · rw [div_le_iff₀ (zero_lt_one.trans hq)]
    have hle := mul_le_mul_of_nonneg_left
      ((neg_le.mp h2.le).trans (le_mul_of_one_le_right hk.le hq.le))
      (show 0 ≤ h^4 by positivity)
    linarith only [hle, cubic_identity Q 0 h]

end Neumann
