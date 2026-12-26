-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import WritheWords

/-!
# The classical sums for the signature and the linking number

Shinohara's sum for the signature and Tuler's sum for the linking number use only the parameters
`(p, q)` of the two-bridge link. Here the signature and the linking number of the diagram of a word
are shown to agree with them, for both relative orientations.
-/

@[expose] public section

namespace Writhe

/-- Shinohara's sum for the signature of `S(p, q)` with `p` even and `q` odd. The sign is fixed so that
the positive Hopf link `S(2, 1)` has signature `-1`. The other relative orientation corresponds to
`q - p`. -/
def shinohara (p : ℕ) (q : ℤ) : ℤ := -∑ i ∈ Finset.Ico 1 p, ((i * q / p).negOnePow : ℤ)

/-- Tuler's sum for the linking number of `S(p, q)` with `p` even and `q` odd. The sign is fixed so
that the positive Hopf link `S(2, 1)` has linking number `1`. The other relative orientation
corresponds to `q - p`. -/
def tuler (p : ℕ) (q : ℤ) : ℤ := ∑ i ∈ Finset.range (p / 2), (((2 * i + 1) * q / p).negOnePow : ℤ)

/-! ### Sums along the grid lines -/

/-- The signs `(-1) ^ (a i + b ⌊i v / u⌋)` over the vertical grid lines `x = i` that the segment
from `(0, 0)` to `(u, v)` crosses. The horizontal grid lines give `grid b a v u`. -/
def grid (a b u v : ℕ) : ℤ := ∑ i ∈ Finset.Ico 1 u, (-1) ^ (a * i + b * (i * v / u))

/-- The segment enters cell number `i + ⌊i v / u⌋` through the line `x = i`, and the height of
this cell is `⌊i v / u⌋`. -/
theorem cell_vertical {u v i : ℕ} (hu : 0 < u) :
    (i + i * v / u + 1) * v / (u + v) = i * v / u := by
  have h1 := Nat.div_mul_le_self (i * v) u
  have h2 := Nat.lt_div_mul_add (a := i * v) hu
  generalize i * v / u = y at *
  exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

/-- The same for the horizontal line `y = j`. -/
theorem cell_horizontal {u v j : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (j + j * u / v + 1) * v / (u + v) = j := by
  have h1 := Nat.div_mul_le_self (j * u) v
  have h2 := Nat.lt_div_mul_add (a := j * u) hv
  generalize j * u / v = x at *
  exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

/-- Every cell on the segment, except the first, is entered through exactly one grid line. -/
theorem sum_cells {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) (F : ℕ → ℕ → ℤ) :
    ∑ k ∈ Finset.Ico 1 (u + v - 1), F k ((k + 1) * v / (u + v)) =
      ∑ i ∈ Finset.Ico 1 u, F (i + i * v / u) (i * v / u) +
        ∑ j ∈ Finset.Ico 1 v, F (j + j * u / v) j := by
  have inj1 : Set.InjOn (fun i => i + i * v / u) (Finset.Ico 1 u : Set ℕ) := by
    intro i _ i' _ e
    have h1 := cell_vertical (v := v) (i := i) hu
    have h2 := cell_vertical (v := v) (i := i') hu
    simp only at e
    rw [e, h2] at h1
    omega
  have inj2 : Set.InjOn (fun j => j + j * u / v) (Finset.Ico 1 v : Set ℕ) := by
    intro j _ j' _ e
    have h1 := cell_horizontal (u := u) (j := j) hu hv
    have h2 := cell_horizontal (u := u) (j := j') hu hv
    simp only at e
    rw [e, h2] at h1
    exact h1.symm
  have disj : Disjoint ((Finset.Ico 1 u).image fun i => i + i * v / u)
      ((Finset.Ico 1 v).image fun j => j + j * u / v) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h2
    rw [Finset.mem_Ico] at hi
    have h3 := cell_vertical (v := v) (i := i) hu
    have h4 := cell_horizontal (u := u) (j := j) hu hv
    rw [e, h3] at h4
    have h5 := Nat.div_mul_le_self (i * v) u
    have h6 := Nat.div_mul_le_self (j * u) v
    rw [h4] at h5 e
    rw [show j * u / v = i by omega] at h6
    have h7 : u ∣ i := h.dvd_of_dvd_mul_right (Dvd.intro_left j (le_antisymm h5 h6))
    exact absurd (Nat.le_of_dvd hi.1 h7) (by omega)
  have cover : (Finset.Ico 1 u).image (fun i => i + i * v / u) ∪
      (Finset.Ico 1 v).image (fun j => j + j * u / v) = Finset.Ico 1 (u + v - 1) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hk
      rw [Finset.mem_Ico]
      rcases hk with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [Finset.mem_Ico] at hi
        have : i * v / u < v := Nat.div_lt_of_lt_mul (by nlinarith)
        generalize i * v / u = y at *
        omega
      · rw [Finset.mem_Ico] at hj
        have : j * u / v < u := Nat.div_lt_of_lt_mul (by nlinarith)
        generalize j * u / v = x at *
        omega
    · rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn inj1,
        Finset.card_image_of_injOn inj2]
      simp only [Nat.card_Ico]
      omega
  rw [← cover, Finset.sum_union disj, Finset.sum_image inj1, Finset.sum_image inj2]
  simp only [cell_vertical hu, cell_horizontal hu hv]

/-- The vertical lines after a letter `R`. -/
theorem grid_add {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) (a b : ℕ) :
    grid a b (u + v) v = (-1) ^ a * (1 + grid a (a + b) u v + grid (a + b) a v u) := by
  have h0 : grid a b (u + v) v = (-1) ^ a +
      ∑ k ∈ Finset.Ico 1 (u + v - 1), (-1) ^ (a * (k + 1) + b * ((k + 1) * v / (u + v))) := by
    have h1 : 1 * v / (u + v) = 0 := Nat.div_eq_of_lt (by omega)
    rw [grid, Finset.sum_eq_sum_Ico_succ_bot (by omega), h1, Finset.sum_Ico_add'
      (fun k => (-1 : ℤ) ^ (a * k + b * (k * v / (u + v)))) 1 (u + v - 1) 1,
      Nat.sub_add_cancel (by omega)]
    simp
  rw [h0, sum_cells hu hv h fun k y => (-1) ^ (a * (k + 1) + b * y), grid, grid, mul_add, mul_add,
    mul_one, Finset.mul_sum, Finset.mul_sum, add_assoc]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [← pow_add] <;> congr 1 <;> ring

/-- The horizontal lines after a letter `R`. -/
theorem grid_shift {v : ℕ} (hv : 0 < v) (u a b : ℕ) :
    grid a b v (u + v) = grid (a + b) b v u := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, Nat.add_mul_div_right _ _ hv]
  congr 1; ring

theorem grid_two_left (b u v : ℕ) : grid 2 b u v = grid 0 b u v :=
  Finset.sum_congr rfl fun i _ => by simp [pow_add, pow_mul]

theorem grid_two_right (a u v : ℕ) : grid a 2 u v = grid a 0 u v :=
  Finset.sum_congr rfl fun i _ => by simp [pow_add, pow_mul]

/-! ### The walk -/

/-- The sums of `(u, v)` in the six states, and the sum `t` of all signs plus the imbalance. -/
def Grid (u v : ℕ) (t : ℤ) : St → Prop
  | (.d, s) => grid 0 1 u v = 0 ∧ grid 1 0 v u = -1 ∧ grid 1 0 u v = 0 ∧
      grid 1 1 v u = -1 - grid 1 1 u v ∧
      t = if s then -2 - 2 * grid 0 1 v u else 2 * grid 1 1 u v
  | (.c, s) => grid 1 0 v u = 0 ∧ grid 1 0 u v = 0 ∧ grid 1 1 u v = 0 ∧ grid 1 1 v u = 0 ∧
      t = if s then -2 - 2 * grid 0 1 v u else 2 * grid 0 1 u v
  | (.b, s) => grid 1 0 v u = 0 ∧ grid 1 0 u v = -1 ∧ grid 0 1 v u = 0 ∧
      grid 1 1 v u = -1 - grid 1 1 u v ∧
      t = if s then 2 * grid 1 1 u v else 2 * grid 0 1 u v

/-- One letter. -/
theorem Grid.step {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) {t : ℤ} {x : St}
    (hx : Grid u v t x) (l : Letter) :
    Grid (grow (u, v) l).1 (grow (u, v) l).2 (t + (dM l x + dT l x + dD l)) (next l x) := by
  have r (a b : ℕ) := grid_add hu hv h a b
  have r' (a b : ℕ) := grid_shift hv u a b
  have k (a b : ℕ) := grid_add hv hu h.symm a b
  have k' (a b : ℕ) := grid_shift hu v a b
  rw [add_comm v u] at k k'
  obtain ⟨p, s⟩ := x
  cases l <;> cases p <;> cases s <;>
    simp [Grid, grow, next, dM, dT, dD, sgn, r, r', k, k', grid_two_left,
      grid_two_right] at hx ⊢ <;> omega

/-- The sums and the signs along a word. -/
theorem grid_word (w : Word) (s : Bool) :
    Grid (fraction w).1 (fraction w).2 (total dM w (.c, s) + total dT w (.c, s) + imbalance w -
      (1 + sgn s)) (final w (.c, s)) := by
  rw [← total_count w (.c, s)]
  induction w using List.reverseRecOn with
  | nil => cases s <;> simp [Grid, fraction, grid, total, final, sgn]
  | append_singleton w l ih =>
    have h := ih.step (fraction_pos w).1 (fraction_pos w).2 (fraction_coprime w) l
    rw [fraction_append, final_append]
    simp only [total_append, total, final]
    convert h using 1
    ring

/-! ### The two sums -/

theorem shinohara_eq (p q : ℕ) : shinohara p q = -grid 0 1 p q := by
  rw [shinohara, grid]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_mul, zero_add, one_mul, ← Int.coe_negOnePow_natCast]
  push_cast; rfl

/-- The other orientation changes the sign of the terms with `i` odd. -/
theorem floor_sub {p : ℕ} (hp : 0 < p) (i q : ℤ) : i * (q - p) / p = i * q / p - i := by
  rw [mul_sub, Int.sub_mul_ediv_right _ _ (by omega)]

theorem shinohara_sub {p : ℕ} (hp : 0 < p) (q : ℕ) : shinohara p (q - p) = -grid 1 1 p q := by
  rw [shinohara, grid]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [floor_sub hp, Int.negOnePow_sub, mul_comm, ← Int.negOnePow_add, one_mul, one_mul,
    ← Int.coe_negOnePow_natCast]
  push_cast; rfl

theorem tuler_sub {p : ℕ} (hp : 0 < p) (q : ℤ) : tuler p (q - p) = -tuler p q := by
  rw [tuler, tuler, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [floor_sub hp, Int.negOnePow_sub, Int.negOnePow_two_mul_add_one]
  simp

/-- Tuler's sum runs over the odd terms of Shinohara's sum. -/
theorem two_mul_tuler {p : ℕ} (hp : Even p) (q : ℕ) :
    2 * tuler p q = grid 0 1 p q - grid 1 1 p q := by
  have key (f : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Finset.range (2 * n), (f i - (-1) ^ i * f i) =
      2 * ∑ i ∈ Finset.range n, f (2 * i + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp [pow_succ, pow_mul]
      ring
  obtain ⟨n, hn⟩ := hp
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp [hn, tuler, grid]
  have h1 := key (fun i => (-1) ^ (i * q / p)) n
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h1
  rw [tuler, grid, grid, ← Finset.sum_sub_distrib, show p / 2 = n by omega]
  rw [show 2 * n = p by omega] at h1
  simp only [pow_zero, one_mul, sub_self, zero_add] at h1
  simp only [zero_mul, zero_add, one_mul, pow_add, h1]
  rfl

/-- The signature and the linking number of the diagram of a word are given by Shinohara's sum and
by Tuler's sum, for both relative orientations. -/
theorem classical_sums (w : Word) (h : TwoComponents w) : ∃ s : Bool,
    signature w s = shinohara (twoBridge w).1 (twoBridge w).2 ∧
    linking w s = tuler (twoBridge w).1 (twoBridge w).2 ∧
    signature w (!s) = shinohara (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) ∧
    linking w (!s) = tuler (twoBridge w).1 ((twoBridge w).2 - (twoBridge w).1) := by
  obtain ⟨s, hs⟩ : ∃ s, final w (.c, s) = (.c, false) := by
    have h1 := (total_dT_flip w .c true).2
    have h2 := final_c w h true
    cases h3 : turn w true
    · exact ⟨true, by rw [h2, h3]⟩
    · exact ⟨false, by rw [← Bool.not_true, h1, h2, h3]⟩
  have hs' : final w (.c, !s) = (.c, true) := by rw [(total_dT_flip w .c s).2, hs]; rfl
  have hp := (twoComponents_iff_even w).1 h
  have g1 := grid_word w s
  have g2 := grid_word w (!s)
  rw [hs] at g1
  rw [hs'] at g2
  obtain ⟨hu, hv⟩ := fraction_pos w
  have e1 := grid_add hu hv (fraction_coprime w) 0 1
  have e2 := grid_add hu hv (fraction_coprime w) 1 1
  have p0 : 0 < (twoBridge w).1 := Nat.add_pos_left hu _
  have m1 := mixedSum_eq w s h
  have m2 := mixedSum_eq w (!s) h
  have s1 := two_mul_signature w s
  have s2 := two_mul_signature w (!s)
  have l1 := signature_eq w s h
  have l2 := signature_eq w (!s) h
  have t := two_mul_tuler hp (twoBridge w).2
  rw [selfSum_eq w _ h] at s1 s2
  rw [linking_flip w h] at l2
  rw [hs] at m1
  rw [hs'] at m2
  refine ⟨s, ?_⟩
  rw [linking_flip w h, tuler_sub p0, shinohara_sub p0, shinohara_eq]
  simp only [twoBridge] at t ⊢
  simp [Grid, sgn, grid_two_left, grid_two_right] at g1 g2 e1 e2 m1 m2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Writhe
