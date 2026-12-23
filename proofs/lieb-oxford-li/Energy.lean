module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
The energy comparison in a real inner product space. In the paper the two vectors
are the weak gradients of the potential and the test function in L²(dν).
The Green identity and the evaluation of the charge energy are explicit inputs.
-/
namespace Neumann

theorem two_point_energy {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u g : X) {D L h Q A : ℝ}
    (hD : 0 < D) (hh : 0 < h) (hscale : 4 * L * h = D)
    (havg : D - 4 * L * h / 3 ≤ A)
    (hgreen : inner ℝ u g = 3 * A)
    (henergy : ‖u‖ ^ 2 ≤ 8 / h + 3 * Q) :
    D ^ 3 ≤ (8 * L + (3 / 4) * Q * D) * ‖g‖ ^ 2 := by
  have hcs : 2 * D ≤ ‖u‖ * ‖g‖ := by
    apply le_trans _ (abs_real_inner_le_norm u g)
    rw [hgreen]
    apply le_trans _ (le_abs_self _)
    linarith
  have hs : 4 * D ^ 2 ≤ (8 / h + 3 * Q) * ‖g‖ ^ 2 := by
    calc
      4 * D ^ 2 = (2 * D) ^ 2 := by ring
      _ ≤ (‖u‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
      _ = ‖u‖ ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right henergy (sq_nonneg _)
  have hdiv : D * (8 / h) = 32 * L := by
    rw [← hscale]
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left hs hD.le
  rw [← mul_assoc D (8 / h + 3 * Q), mul_add, hdiv] at hm
  linarith only [hm]

/-- Reciprocal-radius specialization. The energy can be any nonnegative number. -/
theorem reciprocal_radius {a t Q E : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : (t / (a * (a + t))) ^ 3 ≤
      (8 * (1 / a ^ 2) + (3 / 4) * Q * (t / (a * (a + t)))) * E) :
    t ^ 3 ≤ (8 * a * (a + t) ^ 3 + (3 / 4) * t * a ^ 2 * (a + t) ^ 2 * Q) * E := by
  have hat : 0 < a + t := by positivity
  field_simp at h
  linarith only [h]

/-- The negative interaction of the pair can be retained even when Q is negative. -/
theorem retain_cross {b d B H K : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hd' : d ≤ 2 * b) (hH : H ≤ K) :
    B - 2 / d + H ≤ B + (K - 1 / b) := by
  have hx : 1 / b ≤ 2 / d := by
    rw [div_le_div_iff₀ hb hd]
    linarith
  linarith

end Neumann
