/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportOrbit
public import GHZ.SupportSort
public import GHZ.SupportCompress

/-! Choose a slice axis and compress the other two slices. -/

@[expose] public section

namespace ThreeLabel.Ternary

variable {X : Tensor} {a b c : Fin 3 → ℝ}

/-- With increasing weights, the smallest slice can use only the last column
when even the largest row and next-to-last column have nonpositive weight. -/
private theorem thin_column (ha : Monotone a) (hb : Monotone b)
    (hs : Supported X a b c) (h : a 2 + b 1 + c 0 ≤ 0) :
    ∀ i j, j ≠ 2 → X i j 0 = 0 := by
  intro i j hj
  by_contra he
  have hi' := ha (show i ≤ 2 by omega)
  have hj' := hb (show j ≤ 1 by omega)
  linarith only [hs i j 0 he, hi', hj', h]

/-- If the minimum on the slice leg is at most the mean of the other minima,
one order of the in-slice indices has a nonpositive boundary weight. -/
private theorem boundary (sa : ∑ i, a i = 0) (sb : ∑ i, b i = 0)
    (h : 2 * c 0 ≤ a 0 + b 0) : a 2 + b 1 + c 0 ≤ 0 ∨ b 2 + a 1 + c 0 ≤ 0 := by
  norm_num [Fin.sum_univ_succ] at sa sb
  by_cases hl : a 2 + b 1 + c 0 ≤ 0
  · exact Or.inl hl
  exact Or.inr (by linarith only [h, hl, sa, sb])

/-- At least one of the three minima lies below or at the mean of the other two. -/
theorem ordered_pattern (ha : Ordered a) (hb : Ordered b) (hc : Ordered c)
    (hs : Supported X a b c) : Pattern X := by
  have orient {Y : Tensor} {d e f : Fin 3 → ℝ} (hd : Ordered d) (he : Ordered e)
      (hf : Ordered f) (h : Supported Y d e f) (hm : 2 * f 0 ≤ d 0 + e 0) : Oriented Y := by
    rcases boundary hd.2 he.2 hm with hl | hl
    · exact Or.inl (compress_slice (by simp [hd.2, he.2, hf.2]) h
        (thin_column hd.1 he.1 h hl))
    have swap : Supported (exchange Y) e d f := by
      intro i j k hne
      rw [add_comm (e i)]
      exact h j i k hne
    exact Or.inr (compress_slice (by simp [hd.2, he.2, hf.2]) swap
      (thin_column he.1 hd.1 swap hl))
  have shift {Y : Tensor} {d e f : Fin 3 → ℝ} (h : Supported Y d e f) :
      Supported (cycleLegs Y) e f d := by
    intro i j k hne
    rw [add_comm _ (d k), ← add_assoc]
    exact h k i j hne
  by_cases hl : 2 * c 0 ≤ a 0 + b 0
  · exact Or.inl (orient ha hb hc hs hl)
  by_cases hm : 2 * a 0 ≤ b 0 + c 0
  · exact Or.inr (Or.inl (orient hb hc ha (shift hs) hm))
  exact Or.inr (Or.inr (orient hc ha hb (shift (shift hs)) (by linarith only [hl, hm])))

/-- A point whose determinant-one orbit approaches zero has the single allowed
support pattern after local unitary changes and a permutation of its factors. -/
theorem pattern_of_null (hx : X ∈ nullCone) : Pattern X := by
  obtain ⟨U, V, W, d, e, f, hd, he, hf, hs⟩ := weighted_of_null hx
  obtain ⟨P, Q, R, _, _, _, hp, hq, hr, hs'⟩ := order_support hd he hf hs
  exact pattern_move U V W (pattern_move P Q R (ordered_pattern hp hq hr hs'))

end ThreeLabel.Ternary
