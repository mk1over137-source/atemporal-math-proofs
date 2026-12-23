/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockAction

/-! Lower bounds for the complementary action and invertibility on the binary cube. -/

@[expose] public section

namespace ThreeLabel.Ternary
open Binary
noncomputable section

/-- Transform the last index and rotate it to the front. Three steps restore the order. -/
private def turn (A : BMat) (X : Cube) : Cube :=
  WithLp.toLp 2 fun p => ∑ i, A p.1 i * X (p.2.1, p.2.2, i)

/-- Sum the one-leg estimate over the two unchanged indices. -/
private theorem turn_lower {A : BMat} {d : ℝ} (ha : Lower A d) (X : Cube) :
    d * ‖X‖ ^ 2 ≤ ‖turn A X‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => ha (fun k => X (i, j, k))

/-- Multiply the three squared lower bounds. Only the two outer factors need signs. -/
theorem act_lower {A B C : BMat} {d e f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : Lower A d) (hb : Lower B e) (hc : Lower C f) (X : Cube) :
    d * e * f * ‖X‖ ^ 2 ≤ ‖act A B C X‖ ^ 2 := by
  have ht : act A B C X = turn A (turn B (turn C X)) := by
    ext p
    simp only [act, turn, WithLp.ofLp_toLp, Finset.mul_sum, mul_assoc]
  rw [ht, mul_assoc, mul_assoc]
  apply le_trans _ (turn_lower ha _)
  apply mul_le_mul_of_nonneg_left _ hd
  exact (mul_le_mul_of_nonneg_left (turn_lower hc X) he).trans (turn_lower hb _)

/-- The cube action as a complex-linear endomorphism. -/
private def actLinear (A B C : BMat) : Cube →ₗ[ℂ] Cube where
  toFun := act A B C
  map_add' X Y := by
    ext p
    simp only [act, WithLp.ofLp_toLp, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r X := by
    ext p
    simp only [act, WithLp.ofLp_toLp, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]

/-- Transforming a difference gives the difference of the transformed cubes. -/
theorem act_sub (A B C : BMat) (X Y : Cube) :
    act A B C (X - Y) = act A B C X - act A B C Y :=
  map_sub (actLinear A B C) X Y

/-- Positive lower bounds imply surjectivity in this finite-dimensional space. -/
theorem act_surjective {A B C : BMat} {d e f : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ha : Lower A d) (hb : Lower B e) (hc : Lower C f) : Function.Surjective (act A B C) := by
  change Function.Surjective (actLinear A B C)
  apply LinearMap.surjective_of_injective
  intro X Y h
  change act A B C X = act A B C Y at h
  by_contra hxy
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have hpos := (mul_pos (mul_pos (mul_pos hd he) hf) hp).trans_le
    (act_lower hd.le he.le ha hb hc (X - Y))
  simp [act_sub, h] at hpos

end
end ThreeLabel.Ternary
