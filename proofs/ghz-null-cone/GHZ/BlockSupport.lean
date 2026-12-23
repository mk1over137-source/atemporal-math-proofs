/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockAction

/-! Pull back the four excluded cells by replacing each basis with a unitary one. -/

@[expose] public section

open scoped ComplexConjugate
namespace ThreeLabel.Ternary
open Binary
noncomputable section

/-- A zero first row would leave a nontrivial kernel, even if the second row also vanishes. -/
private theorem row_pos (A : BMat)
    (ha : ∀ x : Bool → ℂ, (∀ i, ∑ j, A i j * x j = 0) → ∀ i, x i = 0) :
    0 < ‖A false false‖ ^ 2 + ‖A false true‖ ^ 2 := by
  by_contra! h
  have hx : A false false = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A false true‖])
  have hy : A false true = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A false false‖])
  have hk := ha (fun j => if j then -A true false else A true true) (by
    intro i
    cases i <;> simp [hx, hy, mul_comm])
  have hz : A true false = 0 := by simpa using hk true
  have hw : A true true = 0 := hk false
  exact one_ne_zero (ha (fun _ => 1) (by
    intro i
    cases i <;> simp [hx, hy, hz, hw]) false)

/-- Normalize the first row. For the second row it suffices that the two original
rows together annihilate only the zero vector. -/
private theorem unitary_rows (A : BMat)
    (ha : ∀ x : Bool → ℂ, (∀ i, ∑ j, A i j * x j = 0) → ∀ i, x i = 0) :
    ∃ U : U2, ∀ (i : Bool) (x : Bool → ℂ),
      (∀ t, t ≤ i → ∑ j, A t j * x j = 0) → ∑ j, U i j * x j = 0 := by
  let r := Real.sqrt (‖A false false‖ ^ 2 + ‖A false true‖ ^ 2)
  have hp := row_pos A ha
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  let u := A false false / (r : ℂ)
  let v := A false true / (r : ℂ)
  have hn : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    simp only [u, v, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_pow, ← add_div, r, Real.sq_sqrt hp.le, div_self hp.ne']
  let L : Leg := ⟨u, v, -conj v, conj u, by simpa using hn, by simp, by simp,
    by simp [mul_comm]⟩
  refine ⟨asUnitary L, ?_⟩
  intro i x h
  cases i
  · have hrow (j : Bool) : asUnitary L false j = A false j / (r : ℂ) := by cases j <;> rfl
    simp_rw [hrow, div_mul_eq_mul_div]
    rw [← Finset.sum_div, h _ le_rfl, zero_div]
  · simp [ha x (fun t => h t (by cases t <;> decide))]

/-- Contract three covectors against the cube. -/
private def contract (x y z : Bool → ℂ) (Y : Cube) : ℂ :=
  ∑ a, ∑ b, ∑ c, x a * y b * z c * Y (a, b, c)

/-- Expose the first leg as a row acting on a vector. -/
private theorem contract_first (x y z : Bool → ℂ) (Y : Cube) : contract x y z Y =
    ∑ a, x a * (∑ b, ∑ c, y b * z c * Y (a, b, c)) := by
  simp only [contract, Finset.mul_sum, mul_assoc]

/-- Expose the second leg as a row acting on a vector. -/
private theorem contract_second (x y z : Bool → ℂ) (Y : Cube) : contract x y z Y =
    ∑ b, y b * (∑ a, ∑ c, x a * z c * Y (a, b, c)) := by
  rw [contract, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Expose the third leg as a row acting on a vector. -/
private theorem contract_third (x y z : Bool → ℂ) (Y : Cube) : contract x y z Y =
    ∑ c, z c * (∑ a, ∑ b, x a * y b * Y (a, b, c)) := by
  simp only [contract, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- A lower set of excluded coordinates persists under unitary replacement on each leg. -/
theorem support_pullback (A B C : BMat)
    (ia : ∀ x : Bool → ℂ, (∀ i, ∑ j, A i j * x j = 0) → ∀ i, x i = 0)
    (ib : ∀ x : Bool → ℂ, (∀ i, ∑ j, B i j * x j = 0) → ∀ i, x i = 0)
    (ic : ∀ x : Bool → ℂ, (∀ i, ∑ j, C i j * x j = 0) → ∀ i, x i = 0)
    (Y : Cube) (h000 : act A B C Y (false, false, false) = 0)
    (h001 : act A B C Y (false, false, true) = 0)
    (h010 : act A B C Y (false, true, false) = 0)
    (h100 : act A B C Y (true, false, false) = 0) :
    Y ∈ unitaryPositive := by
  obtain ⟨U, hu⟩ := unitary_rows A ia
  obtain ⟨V, hv⟩ := unitary_rows B ib
  obtain ⟨W, hw⟩ := unitary_rows C ic
  have zero (i j k : Bool) (h : signed 1 i + signed 1 j + signed 1 k ≤ 0) :
      act A B C Y (i, j, k) = 0 := by
    cases i <;> cases j <;> cases k
    · exact h000
    · exact h001
    · exact h010
    · norm_num [signed] at h
    · exact h100
    all_goals norm_num [signed] at h
  have mono : Monotone (signed 1) := by
    intro i j hij
    cases i <;> cases j <;> norm_num [signed]
    exact (by decide : ¬ (true ≤ false)) hij
  refine ⟨U, V, W, 1, 1, 1, zero_le_one, zero_le_one, zero_le_one, ?_⟩
  intro i j k h
  change contract (U i) (V j) (W k) Y = 0
  rw [contract_first]
  apply hu
  intro a ha
  rw [← contract_first, contract_second]
  apply hv
  intro b hb
  rw [← contract_second, contract_third]
  apply hw
  intro c hc
  rw [← contract_third]
  exact zero a b c ((add_le_add (add_le_add (mono ha) (mono hb)) (mono hc)).trans h)

end
end ThreeLabel.Ternary
