/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportDefs

/-! Composition and continuity of the coordinate action. -/

@[expose] public section

namespace ThreeLabel.Ternary

/-- Successive actions multiply in each factor. -/
theorem move_mul (A B C D E F : M3) (X : Tensor) :
    move A B C (move D E F X) = move (A * D) (B * E) (C * F) X := by
  funext i j k
  simp only [move, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  have shuffle (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g) =
      ∑ d, ∑ e, ∑ g, ∑ c, ∑ b, ∑ a, f a b c d e g := by
    have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (p q : Fin 3 × Fin 3 × Fin 3) => f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
    simp only [Fintype.sum_prod_type] at h
    rw [h]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun g _ => ?_
    conv_lhs =>
      arg 2
      ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [shuffle]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The identity fixes every coordinate. -/
theorem move_one (X : Tensor) : move 1 1 1 X = X := by
  funext i j k
  simp [move, Matrix.one_apply]

/-- Change the row index only. -/
theorem move_first (A : M3) (X : Tensor) (i j k : Fin 3) :
    move A 1 1 X i j k = ∑ l, A i l * X l j k := by
  simp [move, Matrix.one_apply]

/-- Change the column index only. -/
theorem move_second (B : M3) (X : Tensor) (i j k : Fin 3) :
    move 1 B 1 X i j k = ∑ l, B j l * X i l k := by
  simp [move, Matrix.one_apply, Finset.sum_ite_irrel]

/-- Change the slice index only. -/
theorem move_third (C : M3) (X : Tensor) (i j k : Fin 3) :
    move 1 1 C X i j k = ∑ l, C k l * X i j l := by
  simp [move, Matrix.one_apply, Finset.sum_ite_irrel]

/-- Diagonal actions multiply the three coordinate weights. -/
theorem move_diag (a b c : Fin 3 → ℂ) (X : Tensor) (i j k : Fin 3) :
    move (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal c) X i j k =
      a i * b j * c k * X i j k := by
  simp [move, Matrix.diagonal_apply]

/-- Continuity in the local matrices and the tensor simultaneously. -/
theorem continuous_move (i j k : Fin 3) :
    Continuous (fun p : (M3 × M3 × M3) × Tensor =>
      move p.1.1 p.1.2.1 p.1.2.2 p.2 i j k) := by
  unfold move
  fun_prop

/-- Compose the chosen basis changes with a preliminary unitary rotation. -/
theorem reducible_move (U V W : U3) {X : Tensor}
    (h : Reducible (move U.val V.val W.val X)) : Reducible X := by
  obtain ⟨A, B, C, h⟩ := h
  rw [move_mul] at h
  exact ⟨A * U, B * V, C * W, h⟩

/-- The identity basis suffices on the specified subspace. -/
theorem reducible_of_fits {X : Tensor} (h : Fits X) : Reducible X :=
  ⟨1, 1, 1, show Fits (move 1 1 1 X) from (move_one X).symm ▸ h⟩

end ThreeLabel.Ternary
