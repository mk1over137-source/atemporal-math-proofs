/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.Combined
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Coordinates and Euclidean norm on three binary legs. -/

@[expose] public section

open scoped ComplexConjugate
namespace ThreeLabel.Binary
noncomputable section

/-- The eight complex amplitudes of a binary three-leg tensor with the Euclidean norm. -/
abbrev Cube := EuclideanSpace ℂ (Bool × Bool × Bool)

/-- The coordinate vector at the lower corner. -/
def low : Cube := EuclideanSpace.single (false, false, false) 1

/-- The coordinate vector at the opposite corner. -/
def high : Cube := EuclideanSpace.single (true, true, true) 1

/-- First column of the binary basis change. -/
def Leg.left (U : Leg) (i : Bool) : ℂ := if i then U.z else U.x

/-- Second column of the binary basis change. -/
def Leg.right (U : Leg) (i : Bool) : ℂ := if i then U.w else U.y

/-- One output coordinate of a binary basis change. -/
def Leg.mix (U : Leg) (a b : ℂ) (i : Bool) : ℂ := U.left i * a + U.right i * b

/-- A binary change of basis preserves the sum of squared moduli. -/
theorem Leg.energy (U : Leg) (a b : ℂ) :
    ‖U.mix a b false‖ ^ 2 + ‖U.mix a b true‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  change ‖U.x * a + U.y * b‖ ^ 2 + ‖U.z * a + U.w * b‖ ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq (U.z * a + U.w * b),
    Complex.normSq_add, Complex.normSq_add]
  simp only [Complex.normSq_eq_norm_sq, U.swap₁, U.swap₂, map_mul]
  rw [show U.x * a * (conj U.y * conj b) = U.x * conj U.y * (a * conj b) by ring,
      show U.z * a * (conj U.w * conj b) = U.z * conj U.w * (a * conj b) by ring,
      U.orth, neg_mul, Complex.neg_re]
  linear_combination (‖a‖ ^ 2 + ‖b‖ ^ 2) * U.total

/-- Mixing commutes with subtraction of pairs. -/
theorem Leg.mix_sub (U : Leg) (a b c d : ℂ) (i : Bool) :
    U.mix (a - b) (c - d) i = U.mix a c i - U.mix b d i := by
  unfold Leg.mix
  ring

/-- Apply the basis change on the first leg. -/
def first (U : Leg) (X : Cube) (i j k : Bool) : ℂ :=
  U.mix (X (false, j, k)) (X (true, j, k)) i

/-- Apply the first two basis changes. -/
def second (U V : Leg) (X : Cube) (i j k : Bool) : ℂ :=
  V.mix (first U X i false k) (first U X i true k) j

/-- Entries after changing bases on all three legs. -/
def coords (U V W : Leg) (X : Cube) (i j k : Bool) : ℂ :=
  W.mix (second U V X i j false) (second U V X i j true) k

/-- The transformed error is the difference of the transformed tensors. -/
theorem coords_sub (U V W : Leg) (X Y : Cube) (i j k : Bool) :
    coords U V W (X - Y) i j k = coords U V W X i j k - coords U V W Y i j k := by
  simp only [coords, second, first, PiLp.sub_apply, Leg.mix_sub]

/-- Transformed coordinates of the weighted binary diagonal. -/
theorem coords_diag (U V W : Leg) (α : ℂ) (i j k : Bool) :
    coords U V W (α • low + high) i j k =
      α * (U.left i * V.left j * W.left k) + U.right i * V.right j * W.right k := by
  simp [coords, second, first, Leg.mix, low, high]
  ring

/-- Sum the three one-leg energy identities to recover the full squared norm. -/
theorem parseval (U V W : Leg) (X : Cube) :
    (∑ i, ∑ j, ∑ k, ‖coords U V W X i j k‖ ^ 2) = ‖X‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coords, add_comm (‖W.mix _ _ true‖ ^ 2), W.energy]
  have hv (i k : Bool) := V.energy (first U X i false k) (first U X i true k)
  have hu (j k : Bool) :
      ‖first U X false j k‖ ^ 2 + ‖first U X true j k‖ ^ 2 =
        ‖X (false, j, k)‖ ^ 2 + ‖X (true, j, k)‖ ^ 2 := U.energy _ _
  simp only [second]
  linarith only [
    hv false false, hv false true, hv true false, hv true true,
    hu false false, hu false true, hu true false, hu true true]

end
end ThreeLabel.Binary
