-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDipole

@[expose] public section

/-! # Bounding the soft energy by the reaction at the low plate -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {P : Profiles} {D : Domain n} {p q e : Space n} {l : ℝ} {u : Space n → ℝ}

private theorem self_pair (A : Space n →L[ℝ] ℝ) : pairGrad A A = ‖A‖ ^ 2 := by
  unfold pairGrad
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map]

/-- Test by the solution minus its ceiling. -/
theorem NeumannEquation.energy_test (h : NeumannEquation D P l p q u) (hu : P.Good u) :
    energy D.w u = l * ∫ x, D.w x * reaction P p q u x * (u x - P.s) := by
  have hv : LipschitzWith P.K (fun x => u x - P.s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    exact hu.1.dist_le_mul x y
  simpa only [energy, fderiv_sub_const, self_pair] using
    h _ _ (h1_lipschitz D hv).weak.2

private theorem hinge_charge (L U v s : ℝ) (hl : L ≤ s) (hu : 0 ≤ U) :
    (max (L - v) 0 - max (v - U) 0) * (v - s) +
      (max (L - v) 0 ^ 2 + max (v - U) 0 ^ 2) ≤ s * max (v - U) 0 := by
  have ha := mul_nonneg (le_max_right (L-v) 0) (sub_nonneg.mpr hl)
  have hb := mul_nonneg (le_max_right (v-U) 0) hu
  rcases le_total v L with h | h <;> rcases le_total U v with g | g <;>
    simp only [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr g), max_eq_right (sub_nonpos.mpr g)] at * <;>
    linarith only [ha, hb]

/-- A lower bound for the total strength of the low plate, including the penalty. -/
theorem NeumannEquation.charge (h : NeumannEquation D P l p q u) (hu : P.Good u)
    (hl : 0 ≤ l) :
    cost P D.w l p q u ≤ P.s * (l * ∫ x, D.w x * max (u x - P.U ‖x - q‖) 0) := by
  have hc := hu.1.continuous
  have hU := P.hU.continuous
  have ha := loss_integrable D.int D.off P.hL.continuous hc p
  have hb : Integrable (fun x => D.w x * max (u x - P.U ‖x - q‖) 0 ^ 2) :=
    weight_mul_continuous D.int D.off (by fun_prop)
  have hi : Integrable (fun x => D.w x * max (u x - P.U ‖x - q‖) 0) :=
    weight_mul_continuous D.int D.off (by fun_prop)
  have hj : Integrable (fun x => D.w x * reaction P p q u x * (u x - P.s)) := by
    simp_rw [mul_assoc]
    exact weight_mul_continuous D.int D.off ((reaction_cont P p q hc).mul (hc.sub continuous_const))
  unfold cost penalty loss
  simp only [neg_sub_neg]
  rw [h.energy_test hu, ← mul_add, mul_left_comm P.s l]
  apply mul_le_mul_of_nonneg_left _ hl
  have hab := ha.add hb
  simp only [Pi.add_def] at hab
  rw [← integral_add ha hb, ← integral_add hj hab, ← integral_const_mul]
  apply integral_mono (hj.add (ha.add hb)) (hi.const_mul _)
  intro x
  simp only [Pi.add_apply, reaction]
  have ht := mul_le_mul_of_nonneg_left
    (hinge_charge _ _ (u x) _ (P.bL ‖x - p‖).2 (P.bU ‖x - q‖).1) (D.nn x)
  linarith only [ht]

end Weighted
