/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportPencil
public import GHZ.SupportPlane
public import GHZ.SupportCells

/-! The zero exceptional slice. A singular pencil member leaves only two
column vectors to annihilate by a common row on the first leg. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- A nonzero linear functional can be normalized to the first row of a unitary.
Only its kernel matters for the support argument. -/
private theorem first_row {x : Fin 3 → ℂ} (hx : x ≠ 0) :
    ∃ U : U3, ∀ y : Fin 3 → ℂ, (∑ l, x l * y l) = 0 → (∑ l, U 0 l * y l) = 0 := by
  by_cases hp : x 0 ≠ 0 ∨ x 1 ≠ 0
  · obtain ⟨V, r, hv, _, hr⟩ := mix_plane (by decide : (0 : Fin 3) ≠ 1) _ _ hp
    obtain ⟨W, s, _, _, hs⟩ := mix_plane (by decide : (0 : Fin 3) ≠ 2) 1 (r * x 2)
      (Or.inl one_ne_zero)
    refine ⟨W * V, fun y hy => ?_⟩
    change ((W.val * V.val).mulVec y) 0 = 0
    rw [← Matrix.mulVec_mulVec]
    change (∑ l, W 0 l * (∑ m, V l m * y m)) = 0
    rw [hs, hr, hv.1 y 2 (by decide) (by decide)]
    rw [Fin.sum_univ_three] at hy
    linear_combination s * r * hy
  push Not at hp
  have h₂ : x 2 ≠ 0 := by
    intro h
    apply hx
    funext i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact h
  obtain ⟨U, s, _, _, hs⟩ := mix_plane (by decide : (0 : Fin 3) ≠ 2) 0 (x 2) (Or.inr h₂)
  refine ⟨U, fun y hy => ?_⟩
  simp only [Fin.sum_univ_three, hp.1, hp.2, zero_mul, zero_add] at hy
  rw [hs, zero_mul, hy, add_zero, mul_zero]

/-- Two columns in dimension three have a common unit row annihilating them. -/
private theorem common_row (x y : Fin 3 → ℂ) :
    ∃ U : U3, (∑ l, U 0 l * x l) = 0 ∧ (∑ l, U 0 l * y l) = 0 := by
  let M : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun i => if i = 0 then x else y
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hm : M.mulVec v = 0 := LinearMap.mem_ker.mp hv
  obtain ⟨U, hu⟩ := first_row hv0
  refine ⟨U, hu x ?_, hu y ?_⟩
  · simpa [M, Matrix.mulVec, dotProduct, mul_comm (v _)] using congrFun hm 0
  · simpa [M, Matrix.mulVec, dotProduct, mul_comm (v _)] using congrFun hm 1

/-- Take the singular linear combination in slice one and use its kernel
as the first functional on the column index. -/
private theorem clear_column (X : Tensor) :
    ∃ V W : U3, Plane W 1 2 ∧ ∀ i, move 1 V.val 1 (move 1 1 W.val X) i 0 1 = 0 := by
  obtain ⟨a, b, x, hab, hx, h⟩ :=
    pencil_kernel (Matrix.of fun i j => X i j 1) (Matrix.of fun i j => X i j 2)
  obtain ⟨W, r, hw, _, hr⟩ := mix_plane (by decide : (1 : Fin 3) ≠ 2) a b hab
  obtain ⟨V, hv⟩ := first_row hx
  refine ⟨V, W, hw, fun i => ?_⟩
  rw [move_second]
  apply hv
  simp only [move_third, hr, mul_left_comm (x _) r, ← Finset.mul_sum]
  rw [show (∑ j, x j * (a * X i j 1 + b * X i j 2)) = 0 from h i, mul_zero]

/-- If the exceptional slice vanishes, first clear a column in slice one.
A single common annihilator then kills both remaining forbidden coordinates. -/
theorem compress_zero {X : Tensor} (hz : ∀ i j, X i j 0 = 0) : Reducible X := by
  obtain ⟨V, W, hw, hcol⟩ := clear_column X
  let Y := move 1 V.val 1 (move 1 1 W.val X)
  have hy (i j) : Y i j 0 = 0 := by
    have fixed (l : Fin 3) : move 1 1 W.val X i l 0 = 0 := by
      rw [move_third, hw.1 (X i l) 0 (by decide) (by decide), hz]
    simp only [Y, move_second, fixed, mul_zero, Finset.sum_const_zero]
  have hc (i) : Y i 0 1 = 0 := hcol i
  obtain ⟨U, hu, hu'⟩ := common_row (fun l => Y l 1 1) (fun l => Y l 0 2)
  refine reducible_move 1 1 W (reducible_move 1 V 1 ⟨U, 1, 1, ?_⟩)
  change Fits (move U.val 1 1 Y)
  apply fits_cells
  · intro i j _
    simp only [move_first, hy, mul_zero, Finset.sum_const_zero]
  · simp only [move_first, hc, mul_zero, Finset.sum_const_zero]
  · rw [move_first]
    exact hu
  · simp only [move_first, hc, mul_zero, Finset.sum_const_zero]
  · rw [move_first]
    exact hu'

end ThreeLabel.Ternary
