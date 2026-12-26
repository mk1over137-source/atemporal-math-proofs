-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PetalCassonModel
public import PetalCassonShift
public import PetalMean
public import PetalTheorem

/-!
# The Casson invariant of random petal diagrams

The Casson formula on star diagrams satisfies `FiniteTypeFacts 2`. This is proved here from the
formula alone. So the limit law and the theorem on the moments hold for it without a hypothesis from
topology. The mean over all petal diagrams with `2 n + 1` petals is `n (n - 1) / 24`.
-/

@[expose] public section

namespace Petal

open Finset

variable {K n : ℕ}

/-! ### The order -/

/-- A term that depends on two bits has order at most two. -/
theorem sum_flip_eq_zero {N : ℕ} (c : Choice N) (F : Bool → Bool → ℝ) (e f : Crossing N)
    {S : Finset (Crossing N)} (hS : S.card = 3) :
    ∑ T ∈ S.powerset, (-1) ^ T.card * F (flip c T e) (flip c T f) = 0 := by
  obtain ⟨x, hx, hxe⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e, f} : Finset (Crossing N)).card < S.card by
      have := card_le_two (a := e) (b := f)
      omega)
  simp only [mem_insert, mem_singleton, not_or] at hxe
  rw [← insert_erase hx, sum_powerset_insert (notMem_erase x S), ← sum_add_distrib]
  refine sum_eq_zero fun T hT ↦ ?_
  have h1 : x ∉ T := fun h ↦ notMem_erase x S (mem_powerset.1 hT h)
  have h2 (y : Crossing N) (hy : x ≠ y) : flip c (insert x T) y = flip c T y := by
    simp [flip, hy.symm]
  rw [h2 e hxe.1, h2 f hxe.2, card_insert_of_notMem h1]
  ring

theorem casson_alternating {N : ℕ} (c : Choice N) (S : Finset (Crossing N)) (hS : S.card = 3) :
    ∑ T ∈ S.powerset, (-1) ^ T.card * (casson (flip c T) : ℝ) = 0 := by
  simp only [casson, Int.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun f _ ↦ ?_
  exact sum_flip_eq_zero c (fun x y ↦ ((if Crosses N e.1.1 e.1.2 ∧ Crosses N f.1.1 f.1.2 ∧
    Linked e.1.1 e.1.2 f.1.1 f.1.2 ∧ x = false ∧ y = true then
      -(-1) ^ (e.1.1 + e.1.2 + f.1.1 + f.1.2 : ℕ) else 0 : ℤ) : ℝ)) e f hS

/-! ### The formula for heights -/

theorem sum_crossing {N : ℕ} {F : ℕ → ℕ → ℤ} (hF : ∀ p q, ¬p < q → F p q = 0) :
    ∑ e : Crossing N, F e.1.1 e.1.2 = ∑ p ∈ range N, ∑ q ∈ range N, F p q := by
  simp only [sum_range]
  rw [← Fintype.sum_prod_type' (f := fun p q : Fin N ↦ F p q),
    ← sum_subset (subset_univ (univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)) fun p _ hp ↦
      hF p.1 p.2 (by simpa using hp)]
  exact (sum_subtype _ (by simp) fun p : Fin N × Fin N ↦ F p.1 p.2).symm

/-- The pair of the first and the last strand is not linked with any crossing. -/
theorem Linked.not_wrap {p q r s : ℕ} (h : Linked p q r s) (hK : Even K) (hpq : p < q) (hrs : r < s)
    (hq : q ≤ K) (hs : s ≤ K) : ¬(p = 0 ∧ q = K) ∧ ¬(r = 0 ∧ s = K) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    obtain rfl : s = q := by
      have := h.2.2
      simp only [Precedes] at this
      omega
    exact Nat.not_odd_zero ((linked_last_last hpq hrs hK).1 h).2.1
  · rintro ⟨rfl, rfl⟩
    obtain rfl : p = 0 := by
      have := h.1
      simp only [Precedes] at this
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpq.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrs.ne'
    exact (Nat.even_add_one.1 hK) ((linked_first_first j k).1 h).2.2

/-- On the diagrams given by heights the Casson formula is `gauss`. -/
theorem casson_ofHeights (hK : Even K) {h : Fin (K + 1) → ℝ} (hh : h.Injective) {g : ℕ → ℝ}
    (hg : ∀ i : Fin (K + 1), g i = h i) : casson (ofHeights h) = gauss (K + 1) g := by
  have h1 (e f : Crossing (K + 1)) :
      (if Crosses (K + 1) e.1.1 e.1.2 ∧ Crosses (K + 1) f.1.1 f.1.2 ∧
        Linked e.1.1 e.1.2 f.1.1 f.1.2 ∧ ofHeights h e = false ∧ ofHeights h f = true then
          -(-1) ^ (e.1.1 + e.1.2 + f.1.1 + f.1.2 : ℕ) else 0 : ℤ)
        = term g e.1.1 e.1.2 f.1.1 f.1.2 := by
    have h2 : h e.1.1 ≠ h e.1.2 := fun h3 ↦ e.2.ne (hh h3)
    have h3 : ofHeights h e = false ↔ g e.1.1 < g e.1.2 := by
      rw [hg, hg, ofHeights, decide_eq_false_iff_not, not_lt, h2.le_iff_lt]
    have h4 : ofHeights h f = true ↔ g f.1.2 < g f.1.1 := by
      rw [hg, hg, ofHeights, decide_eq_true_iff]
    simp only [term, h3, h4, Crosses]
    refine if_congr ⟨by tauto, fun h5 ↦ ?_⟩ rfl rfl
    have := h5.2.2.1.not_wrap hK e.2 f.2 (Nat.lt_succ_iff.1 e.1.2.2) (Nat.lt_succ_iff.1 f.1.2.2)
    simp only [Nat.add_right_cancel_iff]
    tauto
  simp only [casson, h1]
  rw [gauss, sum_crossing (F := fun p q ↦ ∑ f : Crossing (K + 1), term g p q f.1.1 f.1.2)]
  · exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
      sum_crossing fun r s h2 ↦ ite_eq_right (by omega)
  · exact fun p q h2 ↦ sum_eq_zero fun f _ ↦ ite_eq_right (by omega)

theorem gauss_congr {g g' : ℕ → ℝ} (h : ∀ i < K, g i = g' i) : gauss K g = gauss K g' := by
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ sum_congr rfl fun r hr ↦
    sum_congr rfl fun s hs ↦ ?_
  simp only [mem_range] at hp hq hr hs
  rw [term, term, h p hp, h q hq, h r hr, h s hs]

/-- The heights repeated with period `K + 1`. -/
def wrap (h : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := h (Fin.ofNat (K + 1) j)

theorem ofNat_add_inj {a b : ℕ} (i : ℕ) (ha : a < K + 1) (hb : b < K + 1)
    (h : Fin.ofNat (K + 1) (a + i) = Fin.ofNat (K + 1) (b + i)) : a = b :=
  (Nat.ModEq.add_right_cancel' i (congrArg Fin.val h)).eq_of_lt_of_lt ha hb

theorem ofNat_add (i : Fin (K + 1)) : Fin.ofNat (K + 1) (0 + i) = i := by simp

/-- Any strand can be made the first one. -/
theorem casson_eq_gauss (hK : Even K) {h : Fin (K + 1) → ℝ} (hh : h.Injective) (i : ℕ) :
    casson (ofHeights h) = gauss (K + 1) fun j ↦ wrap h (j + i) := by
  induction i with
  | zero => exact casson_ofHeights hK hh fun i ↦ by simp [wrap]
  | succ i ih =>
    rw [ih, gauss_shift hK]
    · simp only [add_right_comm _ 1 i, add_assoc]
    · simp only [wrap]
      congr 1
      ext
      rw [Fin.val_ofNat, Fin.val_ofNat, show K + 1 + i = 0 + i + (K + 1) by ring, Nat.add_mod_right]
    · exact fun a ha b hb hab ↦ ofNat_add_inj i (by omega) (by omega) (hh hab)

/-! ### The three facts -/

theorem casson_rotate (hK : Even K) {h h' : Fin (K + 1) → ℝ} (hh : h.Injective) (i : Fin (K + 1))
    (top : ∀ j ≠ i, h j < h i) (bottom : ∀ j ≠ i, h' i < h' j) (rest : ∀ j ≠ i, h' j = h j) :
    casson (ofHeights h) = casson (ofHeights h') := by
  have hh' : h'.Injective := fun a b hab ↦ by
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · exact absurd hab (ha ▸ bottom b hb).ne
    · exact absurd hab (hb ▸ bottom a ha).ne'
    · exact hh (by rwa [rest a ha, rest b hb] at hab)
  have hne (j : ℕ) (hj : j < K) : Fin.ofNat (K + 1) (j + 1 + i) ≠ i := fun e ↦ by
    have := ofNat_add_inj i (by omega) (by omega) (e.trans (ofNat_add i).symm)
    omega
  rw [casson_eq_gauss hK hh i, casson_eq_gauss hK hh' i, gauss_top, gauss_bottom]
  · exact gauss_congr fun j hj ↦ (rest _ (hne j hj)).symm
  · intro j hj
    simp only [wrap, ofNat_add]
    exact bottom _ (hne j hj)
  · intro j hj
    simp only [wrap, ofNat_add]
    exact top _ (hne j hj)

theorem ofNat_skip {i j : ℕ} (hi : i ≤ K + 1) (hj : j < K + 1) :
    Fin.ofNat (K + 3) (j + 2 + i) = skip i (Fin.ofNat (K + 1) (j + i)) := by
  have h1 (x : Fin (K + 1)) : (skip i x).1 = if x.1 < i then x.1 else x.1 + 2 := by
    unfold skip
    split_ifs <;> rfl
  ext
  rw [h1, Fin.val_ofNat, Fin.val_ofNat]
  rcases lt_or_ge (j + i) (K + 1) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_sub_mod (by omega : K + 3 ≤ j + 2 + i),
      Nat.mod_eq_of_lt (by omega : j + i - (K + 1) < K + 1), Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]
    omega

theorem lt_iff_of_not_between {a b x : ℝ} (ha : x ≠ a) (hb : x ≠ b)
    (h : ¬(a < x ∧ x < b) ∧ ¬(b < x ∧ x < a)) : (x < b ↔ x < a) ∧ (b < x ↔ a < x) := by
  grind

theorem casson_remove (hK : Even K) {h : Fin (K + 3) → ℝ} (hh : h.Injective) (i : ℕ)
    (hi : i + 1 < K + 3) (between : ∀ j, ¬(h ⟨i, by omega⟩ < h j ∧ h j < h ⟨i + 1, hi⟩) ∧
      ¬(h ⟨i + 1, hi⟩ < h j ∧ h j < h ⟨i, by omega⟩)) :
    casson (ofHeights h) = casson (ofHeights (h ∘ skip (N := K + 1) i)) := by
  have h0 : wrap h (0 + i) = h ⟨i, by omega⟩ := by
    simp only [wrap, zero_add]
    congr 1
    ext
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : wrap h (1 + i) = h ⟨i + 1, hi⟩ := by
    simp only [wrap, add_comm 1 i]
    congr 1
    ext
    exact Nat.mod_eq_of_lt hi
  have h2 (j) (hj : j < K + 1) : wrap h (j + 2 + i) ≠ wrap h (0 + i) := fun e ↦ by
    have := ofNat_add_inj (K := K + 2) i (by omega) (by omega) (hh e)
    omega
  have h3 (j) (hj : j < K + 1) : wrap h (j + 2 + i) ≠ wrap h (1 + i) := fun e ↦ by
    have := ofNat_add_inj (K := K + 2) i (by omega) (by omega) (hh e)
    omega
  have h4 (j : ℕ) : ¬(wrap h (0 + i) < wrap h j ∧ wrap h j < wrap h (1 + i)) ∧
      ¬(wrap h (1 + i) < wrap h j ∧ wrap h j < wrap h (0 + i)) := by
    rw [h0, h1]
    exact between _
  rw [casson_eq_gauss (K := K + 2) (hK.add even_two) hh i,
    casson_eq_gauss hK (hh.comp (skip_strictMono i).injective) i, gauss_drop (K := K + 1) h2]
  · exact gauss_congr fun j hj ↦ congrArg h (ofNat_skip (by omega) hj)
  · exact fun j hj ↦ (lt_iff_of_not_between (h2 j hj) (h3 j hj) (h4 _)).1
  · exact fun j hj ↦ (lt_iff_of_not_between (h2 j hj) (h3 j hj) (h4 _)).2

/-- **The Casson formula is of finite type and order at most two.** -/
theorem casson_facts : FiniteTypeFacts 2 (fun n (c : Choice (2 * n + 1)) ↦ (casson c : ℝ)) where
  alternating _ c S hS := casson_alternating c S hS
  rotate n _ _ hh i top bottom rest :=
    congrArg Int.cast (casson_rotate (even_two_mul n) hh i top bottom rest)
  remove n _ hh i hi between := congrArg Int.cast (casson_remove (even_two_mul n) hh i hi between)

/-! ### The mean -/

/-- The crossing choice for natural numbers as heights. It can be computed. -/
def natChoice {N : ℕ} (k : Fin N → ℕ) : Choice N := fun p ↦ decide (k p.1.2 < k p.1.1)

theorem ofHeights_natCast {N : ℕ} (k : Fin N → ℕ) :
    ofHeights (fun i ↦ (k i : ℝ)) = natChoice k := by
  funext p
  simp only [ofHeights, natChoice, Nat.cast_lt]

/-- The trefoil has Casson invariant one. -/
theorem casson_trefoil : casson (ofHeights ![0, 2, 4, 1, 3]) = 1 := by
  have h : (![0, 2, 4, 1, 3] : Fin 5 → ℝ) = fun i ↦ ((![0, 2, 4, 1, 3] : Fin 5 → ℕ) i : ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [h, ofHeights_natCast]
  decide +kernel

theorem mean_casson_eq (n : ℕ) : mean n (fun c ↦ (casson c : ℝ))
    = (∑ π : Equiv.Perm (Fin (2 * n + 1)), casson (natChoice fun i ↦ (π i : ℕ)) : ℤ)
      / (2 * n + 1).factorial := by
  simp only [mean, petal, ofHeights_natCast, Int.cast_sum]

/-- **The mean of the Casson invariant** over all petal diagrams with `2 n + 1` petals. -/
theorem mean_casson (n : ℕ) : mean n (fun c ↦ (casson c : ℝ)) = n * (n - 1) / 24 := by
  have h0 := casson_facts.mean_eq 0
  have h1 := casson_facts.mean_eq 1
  have h2 := casson_facts.mean_eq 2
  have s0 : ∑ π : Equiv.Perm (Fin (2 * 0 + 1)), casson (natChoice fun i ↦ (π i : ℕ)) = 0 := by
    decide +kernel
  have s1 : ∑ π : Equiv.Perm (Fin (2 * 1 + 1)), casson (natChoice fun i ↦ (π i : ℕ)) = 0 := by
    decide +kernel
  have s2 : ∑ π : Equiv.Perm (Fin (2 * 2 + 1)), casson (natChoice fun i ↦ (π i : ℕ)) = 10 := by
    decide +kernel
  rw [mean_casson_eq, s0] at h0
  rw [mean_casson_eq, s1] at h1
  rw [mean_casson_eq, s2] at h2
  rw [casson_facts.mean_eq n]
  simp [sum_range_succ, Nat.factorial, Nat.cast_choose_two] at h0 h1 h2 ⊢
  linear_combination (n - (n * (n - 1) / 2 : ℝ) - 1) * h0
    + (n * (n - 1) - n : ℝ) * h1 - (n * (n - 1) / 2 : ℝ) * h2

end Petal
