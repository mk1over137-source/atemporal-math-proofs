/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SliceMass

/-! Pattern A in the order of the descending weights on the third leg. -/

@[expose] public section

namespace ThreeLabel.Ternary
noncomputable section

/-- Unitary basis changes on three levels. -/
abbrev U3 := Matrix.unitaryGroup (Fin 3) ℂ

variable (U V W : U3)

/-- Squared modulus of the distinguished entry on the first slice. -/
def retained : ℝ := ‖diagEntry U V W 2 2 0‖ ^ 2

/-- Mass on the forbidden side of the ternary weight pattern. -/
def loss : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    if i.val + j.val + (if k = 0 then 0 else k.val + 1) < 4
    then ‖diagEntry U V W i j k‖ ^ 2 else 0

/-- Mass of the four forbidden entries outside the first slice. -/
def blockLoss : ℝ :=
  ‖diagEntry U V W 0 0 1‖ ^ 2 + ‖diagEntry U V W 0 1 1‖ ^ 2 +
  ‖diagEntry U V W 1 0 1‖ ^ 2 + ‖diagEntry U V W 0 0 2‖ ^ 2

/-- Separate the first slice from the four remaining forbidden entries. -/
theorem loss_eq : loss U V W = 1 - retained U V W + blockLoss U V W := by
  have h := slice_mass U V W 0
  norm_num [loss, retained, blockLoss, Fin.sum_univ_succ, Fin.val_succ] at h ⊢
  linear_combination h

/-- The discarded part of the first slice alone bounds the loss from below. -/
theorem slice_bound : 1 - retained U V W ≤ loss U V W := by
  rw [loss_eq]
  exact le_add_of_nonneg_right (by unfold blockLoss; positivity)

/-- A retained mass at most one half needs no complementary block estimate. -/
theorem small_entry (hp : retained U V W ≤ 1 / 2) : 1 / 2 ≤ loss U V W := by
  linarith only [hp, slice_bound U V W]

/-- Simultaneous reordering of the three columns. -/
def Layout (a b c : Fin 3) : Prop :=
  (∀ f : Fin 3 → ℝ, ∑ i, f i = f a + f b + f c) ∧
  (∀ f : Fin 3 → ℂ, ∑ i, f i = f a + f b + f c)

/-- Place a prescribed column last. -/
theorem layout_exists (c : Fin 3) : ∃ a b, Layout a b c := by
  fin_cases c
  case' «0» => refine ⟨1, 2, ?_⟩; change Layout 1 2 0
  case' «1» => refine ⟨0, 2, ?_⟩; change Layout 0 2 1
  case' «2» => refine ⟨0, 1, ?_⟩; change Layout 0 1 2
  all_goals
    constructor <;> intro f <;> norm_num [Fin.sum_univ_succ] <;> ring

/-- Exchange the first two columns while fixing the distinguished one. -/
theorem layout_swap {a b c : Fin 3} (h : Layout a b c) : Layout b a c := by
  constructor
  · intro f
    rw [h.1, add_comm (f a)]
  · intro f
    rw [h.2, add_comm (f a)]

end
end ThreeLabel.Ternary
