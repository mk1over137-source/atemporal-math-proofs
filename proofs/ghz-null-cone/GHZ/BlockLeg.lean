/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockAction

/-! Energy of a complementary minor and its omitted column. -/

@[expose] public section

open scoped ComplexConjugate
namespace ThreeLabel.Ternary

/-- A layout lists each column once, so a vector on the first two extends by zero. -/
private theorem extend_pair {a b c : Fin 3} (cols : Layout a b c) (x : Bool → ℂ) :
    ∃ y : Fin 3 → ℂ, y a = x false ∧ y b = x true ∧ y c = 0 := by
  have count (d : Fin 3) := cols.1 (fun i => if d = i then 1 else 0)
  have ha := count a
  have hc := count c
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at ha hc
  have hc' : c ≠ a ∧ c ≠ b := by
    split_ifs at hc <;> first | linarith only [hc] | exact ⟨by assumption, by assumption⟩
  have hba : b ≠ a := by
    rintro rfl
    simp [hc'.1.symm] at ha
  exact ⟨fun i => if i = a then x false else if i = b then x true else 0,
    by simp [hba, hc'.1, hc'.2]⟩

/-- Deleting row k loses at most the squared norm of its two retained coefficients
times the input energy. The remainder is bounded using the omitted entry. -/
theorem minor_lower (U : U3) {i j k a b c : Fin 3} (rows : Layout i j k)
    (cols : Layout a b c) : Lower (minor2 U i j a b) (‖U k c‖ ^ 2) := by
  intro x
  obtain ⟨y, ha, hb, hc⟩ := extend_pair cols x
  have full := unitary_energy U y
  rw [rows.1, cols.1] at full
  simp only [cols.2, ha, hb, hc, mul_zero, add_zero, norm_zero] at full
  have mass := row_energy U k
  rw [cols.1] at mass
  have drop : ‖U k a * x false + U k b * x true‖ ^ 2 ≤
      (‖U k a‖ ^ 2 + ‖U k b‖ ^ 2) * (‖x false‖ ^ 2 + ‖x true‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    simpa [Fintype.sum_bool, norm_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun t : Bool => if t then ‖U k a‖ else ‖U k b‖)
      (fun t : Bool => if t then ‖x false‖ else ‖x true‖)
  simp only [Fintype.sum_bool, minor2, Bool.false_eq_true, ite_false, ite_true,
    add_comm (_ * x true) (_ * x false)]
  linear_combination drop - full + (‖x false‖ ^ 2 + ‖x true‖ ^ 2) * mass

/-- Row orthogonality determines the omitted column on every other row. -/
theorem missing_entry (U : U3) {k a b c : Fin 3} {u : Bool → ℂ} {r : ℝ}
    (cols : Layout a b c) (hl : U k a = U k c * (r : ℂ) * conj (u false))
    (hr : U k b = U k c * (r : ℂ) * conj (u true)) {i : Fin 3} (hi : i ≠ k) :
    U i c = -((r : ℂ) * (U i a * u false + U i b * u true)) := by
  have hk : U k c ≠ 0 := by
    intro hz
    have hs := row_energy U k
    rw [cols.1, hl, hr, hz] at hs
    simp at hs
  have h : ∑ j, conj (U k j) * U i j = 0 :=
    (column_inner (Matrix.UnitaryGroup.transpose U) k i).trans (ite_eq_right hi.symm)
  rw [cols.2, hl, hr] at h
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at h
  apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hk)
  linear_combination h

end ThreeLabel.Ternary
