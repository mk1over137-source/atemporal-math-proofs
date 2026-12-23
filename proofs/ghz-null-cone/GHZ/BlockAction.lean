/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.PatternA

/-! The three complementary two-by-two minors act on a binary cube. -/

@[expose] public section

namespace ThreeLabel.Ternary
open Binary
noncomputable section

/-- Entries of a linear map on a binary leg. -/
abbrev BMat := Bool → Bool → ℂ

/-- Squared lower bound for the action on a single leg. -/
def Lower (A : BMat) (d : ℝ) : Prop :=
  ∀ x : Bool → ℂ, d * (∑ j, ‖x j‖ ^ 2) ≤ ∑ i, ‖∑ j, A i j * x j‖ ^ 2

/-- Apply the three maps to the respective legs of the cube. -/
def act (A B C : BMat) (X : Cube) : Cube :=
  WithLp.toLp 2 fun p => ∑ i, ∑ j, ∑ k, A p.1 i * B p.2.1 j * C p.2.2 k * X (i, j, k)

/-- Retain rows i,j and columns a,b in that order. -/
def minor2 (U : U3) (i j a b : Fin 3) : BMat :=
  fun x y => U (if x then j else i) (if y then b else a)

end
end ThreeLabel.Ternary
