/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.UnitaryLeg

/-! Slice masses and the common dominant column for a rotated diagonal. -/

@[expose] public section

open scoped ComplexConjugate Matrix
open Finset
namespace ThreeLabel
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unitary multiplication preserves the energy of a finite complex vector. -/
theorem unitary_energy (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) :
    (∑ i, ‖∑ j, U i j * x j‖ ^ 2) = ∑ j, ‖x j‖ ^ 2 := by
  have mass (y : ι → ℂ) : ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm _ (conj _)]
  apply Complex.ofReal_injective
  change ((∑ i, ‖(U.val *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) = _
  rw [mass, mass, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self, Matrix.one_mulVec]

/-- Entry of the diagonal tensor after three unitary basis changes. -/
def diagEntry (U V W : Matrix.unitaryGroup ι ℂ) (i j k : ι) : ℂ :=
  ∑ a, U i a * V j a * W k a

/-- Every slice perpendicular to the third leg has unit mass. -/
theorem slice_mass (U V W : Matrix.unitaryGroup ι ℂ) (k : ι) :
    (∑ i, ∑ j, ‖diagEntry U V W i j k‖ ^ 2) = 1 := by
  have step (i : ι) :
      (∑ j, ‖diagEntry U V W i j k‖ ^ 2) = ∑ a, ‖U i a‖ ^ 2 * ‖W k a‖ ^ 2 := by
    simpa only [diagEntry, mul_left_comm (V _ _), ← mul_assoc, norm_mul, mul_pow]
      using unitary_energy V (fun a => U i a * W k a)
  simp_rw [step]
  rw [sum_comm]
  simp only [← sum_mul, column_energy, one_mul, row_energy]

/-- Bound an entry by the overlap of the first two row distributions. -/
theorem entry_bound (U V W : Matrix.unitaryGroup ι ℂ) (i j k : ι) :
    ‖diagEntry U V W i j k‖ ^ 2 ≤ ∑ a, ‖U i a‖ ^ 2 * ‖V j a‖ ^ 2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa only [norm_mul, mul_pow, row_energy, mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun a => ‖U i a * V j a‖) (fun a => ‖W k a‖)

omit [DecidableEq ι] in
/-- Probability vectors with overlap above one half share any majority index. -/
theorem majority_shared (x y : ι → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (tx : ∑ a, x a = 1) (ty : ∑ a, y a = 1)
    (h : 1 / 2 < ∑ a, x a * y a) (b : ι) (hb : 1 / 2 < x b) :
    1 / 2 < y b := by
  classical
  have hx' (a : ι) (ha : a ∈ univ.erase b) : x a ≤ 1 - x b := by
    have hl := single_le_sum (f := x) (fun i _ => hx i) ha
    rwa [sum_erase_eq_sub (mem_univ b), tx] at hl
  have bound : ∑ a ∈ univ.erase b, x a * y a ≤ (1 - x b) * (1 - y b) := by
    calc
      _ ≤ ∑ a ∈ univ.erase b, (1 - x b) * y a :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hx' a ha) (hy a)
      _ = _ := by rw [← mul_sum, sum_erase_eq_sub (mem_univ b), ty]
  rw [sum_erase_eq_sub (mem_univ b)] at bound
  by_contra! he
  nlinarith only [h, bound, mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr he)]

/-- An entry of mass above one half forces a common majority column. -/
theorem common_column (U V W : Matrix.unitaryGroup ι ℂ) (i j k : ι)
    (hp : 1 / 2 < ‖diagEntry U V W i j k‖ ^ 2) :
    ∃ a, 1 / 2 < ‖U i a‖ ^ 2 ∧ 1 / 2 < ‖V j a‖ ^ 2 ∧ 1 / 2 < ‖W k a‖ ^ 2 := by
  have huv := hp.trans_le (entry_bound U V W i j k)
  have huw : 1 / 2 < ∑ a, ‖U i a‖ ^ 2 * ‖W k a‖ ^ 2 := by
    apply lt_of_lt_of_le _ (entry_bound U W V i k j)
    simpa only [diagEntry, mul_right_comm _ (W _ _) (V _ _)] using hp
  have ex : ∃ b, 1 / 2 < ‖U i b‖ ^ 2 := by
    by_contra! h
    apply huv.not_ge
    calc
      _ ≤ ∑ a, 1 / 2 * ‖V j a‖ ^ 2 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h a) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, row_energy, mul_one]
  obtain ⟨b, hb⟩ := ex
  exact ⟨b, hb, majority_shared _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (row_energy U i) (row_energy V j) huv b hb,
    majority_shared _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (row_energy U i) (row_energy W k) huw b hb⟩

end
end ThreeLabel
