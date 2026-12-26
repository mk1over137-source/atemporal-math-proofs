-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import PetalCassonModel

/-!
# The Casson formula for heights on the natural numbers

The sum `gauss K g` is the formula of Polyak and Viro for the strands `0, …, K - 1` with heights
`g`. Here the strands `0` and `K - 1` count as crossing, which makes no difference for odd `K`. We
split off the first strand or the last one. This shows that the sum does not change when a strand is
moved from the beginning to the end, when the top strand moves to the bottom, and when two strands
of neighbouring heights are removed.
-/

@[expose] public section

namespace Petal

open Finset

variable {K j r s : ℕ} {g : ℕ → ℝ} {a b : ℝ}

/-- The term of the crossings `p < q` and `r < s` in the formula for the heights `g`. -/
noncomputable def term (g : ℕ → ℝ) (p q r s : ℕ) : ℤ :=
  if p + 1 < q ∧ r + 1 < s ∧ Linked p q r s ∧ g p < g q ∧ g s < g r then
    -(-1) ^ (p + q + r + s) else 0

/-- The formula for the strands `0, …, K - 1`. -/
noncomputable def gauss (K : ℕ) (g : ℕ → ℝ) : ℤ :=
  ∑ p ∈ range K, ∑ q ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K, term g p q r s

/-- The crossing of an additional strand with strand `j` is linked with the crossing of `r < s`. -/
def Meets (j r s : ℕ) : Prop :=
  r < j ∧ j < s ∨ j = r ∧ Odd r ∧ Odd s ∨ j = s ∧ Even r ∧ Even s

instance (j r s : ℕ) : Decidable (Meets j r s) := by unfold Meets; infer_instance

theorem linked_succ (p q r s : ℕ) :
    Linked (p + 1) (q + 1) (r + 1) (s + 1) ↔ Linked p q r s := by
  simp [Linked, Precedes, MeetsBefore, group]

theorem group_of_lt {p q : ℕ} (h : p < q) : group p q = if p % 2 = q % 2 then 1 else 3 := by
  simp only [group, h.not_gt, ite_false, Nat.even_iff]
  exact if_congr (by omega) rfl rfl

theorem group_of_gt {p q : ℕ} (h : q < p) : group p q = if p % 2 = q % 2 then 2 else 0 := by
  simp only [group, h, ite_true, Nat.even_iff]
  exact if_congr (by omega) rfl rfl

theorem linked_first (h : r + 1 < s) : Linked 0 (j + 1) (r + 1) (s + 1) ↔ Meets j r s := by
  simp only [Linked, Precedes, MeetsBefore, Meets, Nat.even_iff, Nat.odd_iff]
  rcases lt_trichotomy j r with h1 | rfl | h1
  · omega
  · simp only [group_of_gt (Nat.succ_pos j), group_of_lt (by omega : j + 1 < s + 1)]
    split_ifs <;> simp <;> omega
  · rcases lt_trichotomy j s with h2 | rfl | h2
    · omega
    · simp only [group_of_gt (Nat.succ_pos j), group_of_gt (by omega : r + 1 < j + 1)]
      split_ifs <;> simp <;> omega
    · omega

theorem linked_last (h : r + 1 < s) (hj : j < K) (hs : s < K) (hK : Even K) :
    Linked r s j K ↔ Meets j r s := by
  rw [Nat.even_iff] at hK
  simp only [Linked, Precedes, MeetsBefore, Meets, Nat.even_iff, Nat.odd_iff]
  rcases lt_trichotomy j r with h1 | rfl | h1
  · omega
  · simp only [group_of_lt (by omega : j < s), group_of_lt hj]
    split_ifs <;> simp <;> omega
  · rcases lt_trichotomy j s with h2 | rfl | h2
    · omega
    · simp only [group_of_gt h1, group_of_lt hj]
      split_ifs <;> simp <;> omega
    · omega

theorem linked_first_first (j k : ℕ) :
    Linked 0 (j + 1) 0 (k + 1) ↔ j < k ∧ Odd j ∧ Even k := by
  simp only [Linked, Precedes, MeetsBefore, Nat.even_iff, Nat.odd_iff,
    group_of_lt (Nat.succ_pos _)]
  split_ifs <;> simp <;> omega

theorem linked_last_last (hj : j < K) (hr : r < K) (hK : Even K) :
    Linked j K r K ↔ j < r ∧ Odd j ∧ Even r := by
  rw [Nat.even_iff] at hK
  simp only [Linked, Precedes, MeetsBefore, Nat.even_iff, Nat.odd_iff, group_of_gt hj,
    group_of_gt hr]
  split_ifs <;> simp <;> omega

/-- The terms with one crossing on the additional strand, which has height `a`. -/
noncomputable def cross (a : ℝ) (g : ℕ → ℝ) (j r s : ℕ) : ℤ :=
  if r + 1 < s ∧ Meets j r s ∧ a < g j ∧ g s < g r then (-1) ^ (j + r + s) else 0

/-- The terms with two crossings on the additional strand. -/
noncomputable def twice (a : ℝ) (g : ℕ → ℝ) (j k : ℕ) : ℤ :=
  if j < k ∧ Odd j ∧ Even k ∧ a < g j ∧ g k < a then 1 else 0

/-- Split off the first strand. -/
theorem gauss_succ (K : ℕ) (g : ℕ → ℝ) :
    gauss (K + 1) g = gauss K (fun i ↦ g (i + 1))
      + ∑ j ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K, cross (g 0) (fun i ↦ g (i + 1)) j r s
      + ∑ j ∈ range K, ∑ k ∈ range K, twice (g 0) (fun i ↦ g (i + 1)) j k := by
  have h1 (p r s) : term g p 0 r s = 0 := by simp [term]
  have h2 (p q r) : term g p q r 0 = 0 := by simp [term]
  have h3 (p q s) : term g (p + 1) q 0 s = 0 := by simp [term, Linked, Precedes]
  have h4 (p q r s) :
      term g (p + 1) (q + 1) (r + 1) (s + 1) = term (fun i ↦ g (i + 1)) p q r s := by
    simp only [term, linked_succ, Nat.add_lt_add_iff_right]
    congr 1
    ring
  have h5 (j r s) : term g 0 (j + 1) (r + 1) (s + 1) = cross (g 0) (fun i ↦ g (i + 1)) j r s := by
    simp only [term, cross]
    by_cases h : r + 1 < s
    · simp only [linked_first h, Nat.add_lt_add_iff_right, h, true_and]
      have : Meets j r s → 0 < j := by
        simp only [Meets, Nat.even_iff, Nat.odd_iff]; omega
      refine ite_congr (by simp only [eq_iff_iff]; tauto) (fun _ ↦ by ring) fun _ ↦ rfl
    · simp [h]
  have h6 (j k) : term g 0 (j + 1) 0 (k + 1) = twice (g 0) (fun i ↦ g (i + 1)) j k := by
    simp only [term, twice, linked_first_first]
    by_cases h : j < k ∧ Odd j ∧ Even k
    · obtain ⟨h7, h8, h9⟩ := h
      have := h8.pos
      have e : (-1 : ℤ) ^ (0 + (j + 1) + 0 + (k + 1)) = -1 := by
        rw [show 0 + (j + 1) + 0 + (k + 1) = j + k + 2 by ring]
        exact ((h8.add_even h9).add_even even_two).neg_one_pow
      rw [e]
      simp [h7, h8, h9, show 0 < k by omega, this]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
  simp only [gauss, sum_range_succ', h1, h2, h3, h4, h5, h6, sum_add_distrib, sum_const_zero,
    add_zero, zero_add]

/-! ### Alternating sums -/

theorem sum_alt_lt {n : ℕ} (h : n ≤ K) :
    ∑ i ∈ range K, (if i < n then (-1) ^ i else 0 : ℤ) = if Even n then 0 else 1 := by
  rw [← neg_one_geom_sum, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- The signs of the crossings of the additional strand that are linked with a fixed crossing. -/
theorem sum_meets (h : r + 1 < s) (hs : s < K) :
    ∑ j ∈ range K, (if Meets j r s then (-1) ^ j else 0 : ℤ) = 0 := by
  have e (j : ℕ) : (if Meets j r s then (-1) ^ j else 0 : ℤ)
      = (if j < s then (-1) ^ j else 0) - (if j < r + 1 then (-1) ^ j else 0)
        + (if j = r then (if Odd r ∧ Odd s then -1 else 0) else 0)
        + (if j = s then (if Even r ∧ Even s then 1 else 0) else 0) := by
    unfold Meets
    rcases lt_trichotomy j r with h1 | rfl | h1
    · simp [h1.not_gt, h1.ne, show j < s by omega, show j < r + 1 by omega, show j ≠ s by omega]
    · by_cases h2 : Odd j ∧ Odd s
      · simp [h2, h2.1.neg_one_pow, show j < s by omega, show j ≠ s by omega]
      · simp [h2, show j < s by omega, show j ≠ s by omega]
    · rcases lt_trichotomy j s with h2 | rfl | h2
      · simp [h1, h2, h1.ne', h2.ne, show ¬j < r + 1 by omega]
      · by_cases h3 : Even r ∧ Even j
        · simp [h3, h3.2.neg_one_pow, h1.ne', show ¬j < r + 1 by omega]
        · simp [h3, h1.ne', show ¬j < r + 1 by omega]
      · simp [h2.not_gt, h1.ne', h2.ne', show ¬j < r + 1 by omega]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_alt_lt hs.le,
    sum_alt_lt (show r + 1 ≤ K by omega), sum_ite_eq', mem_range, hs, show r < K by omega, ite_true]
  by_cases h1 : Even r <;> by_cases h2 : Even s <;>
    simp [h1, h2, Nat.even_add_one, ← Nat.not_even_iff_odd]

/-- The number of the pairs of crossings on the additional strand. -/
theorem sum_linked (hK : Even K) (hj : j < K) :
    ∑ r ∈ range K, ∑ s ∈ range K,
        (if r + 1 < s ∧ Meets j r s then (-1) ^ (j + r + s) else 0 : ℤ)
      + ∑ k ∈ range K, (if j < k ∧ Odd j ∧ Even k then 1 else 0)
      = ∑ k ∈ range K, (if k < j ∧ Odd k ∧ Even j then 1 else 0) := by
  have e (r s : ℕ) : (if r + 1 < s ∧ Meets j r s then (-1) ^ (j + r + s) else 0 : ℤ)
      = (-1) ^ j * ((if r < j then (-1) ^ r else 0)
          * ((-1) ^ s - (if s < j + 1 then (-1) ^ s else 0)))
        - (if r = j then (if Odd j ∧ Odd s ∧ j + 1 < s then 1 else 0) else 0)
        + (if s = j then (if Even j ∧ Even r ∧ r + 1 < j then 1 else 0) else 0) := by
    unfold Meets
    rcases lt_trichotomy r j with h1 | rfl | h1
    · rcases lt_trichotomy j s with h2 | rfl | h2
      · simp [h1, h2, h1.ne, h2.ne', show r + 1 < s by omega, show ¬s < j + 1 by omega, pow_add,
          mul_assoc]
      · by_cases h3 : Even r ∧ Even j ∧ r + 1 < j
        · simp [h3, h1.ne, h1, (h3.2.1.add h3.1).add h3.2.1]
        · rw [ite_eq_right (by rintro ⟨h4, h5 | h5 | h5⟩ <;> first | omega | exact h3 (by tauto))]
          simp [h1.ne, show ¬(Even j ∧ Even r ∧ r + 1 < j) by tauto]
      · simp [h1.ne, h1.ne', h2.ne, h2.ne', h2.not_gt, show s < j + 1 by omega]
    · by_cases h3 : Odd r ∧ Odd s ∧ r + 1 < s
      · have : (-1 : ℤ) ^ (r + r + s) = -1 := ((Even.add_self r).add_odd h3.2.1).neg_one_pow
        simp [h3, this, show s ≠ r by omega]
      · rw [ite_eq_right (by rintro ⟨h4, h5 | h5 | h5⟩ <;> first | omega | exact h3 (by tauto))]
        by_cases h4 : s = r <;> simp [h3, h4]
    · rw [ite_eq_right (by omega)]
      simp [h1.not_gt, h1.ne', show ¬r + 1 < j by omega]
  have e1 : ∑ s ∈ range K, (if Odd j ∧ Odd s ∧ j + 1 < s then 1 else 0 : ℤ)
      = ∑ k ∈ range K, (if j < k ∧ Odd j ∧ Even k then 1 else 0) := by
    have h := (sum_range_succ (fun s ↦ if Odd j ∧ Odd s ∧ j + 1 < s then 1 else 0 : ℕ → ℤ) K).symm
    rw [sum_range_succ'] at h
    simp only [Nat.not_odd_iff_even.2 hK, false_and, and_false, ite_false, add_zero,
      Nat.not_lt_zero, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.add_lt_add_iff_right] at h
    exact h.trans (sum_congr rfl fun k _ ↦ if_congr (by tauto) rfl rfl)
  have e2 : ∑ r ∈ range K, (if Even j ∧ Even r ∧ r + 1 < j then 1 else 0 : ℤ)
      = ∑ k ∈ range K, (if k < j ∧ Odd k ∧ Even j then 1 else 0) := by
    have h := sum_range_succ (fun k ↦ if k < j ∧ Odd k ∧ Even j then 1 else 0 : ℕ → ℤ) K
    rw [sum_range_succ'] at h
    simp only [hj.not_gt, false_and, and_false, ite_false, add_zero, Nat.not_odd_zero,
      Nat.odd_add_one, Nat.not_odd_iff_even] at h
    exact (sum_congr rfl fun k _ ↦ if_congr (by tauto) rfl rfl).trans h
  have e3 : ∑ s ∈ range K, ((-1) ^ s - (if s < j + 1 then (-1) ^ s else 0) : ℤ)
      = if Even j then -1 else 0 := by
    rw [sum_sub_distrib, sum_alt_lt hj, neg_one_geom_sum]
    by_cases h : Even j <;> simp [hK, h, Nat.even_add_one]
  have e4 : ∑ r ∈ range K, ∑ s ∈ range K, (-1) ^ j * ((if r < j then (-1) ^ r else 0)
      * ((-1) ^ s - (if s < j + 1 then (-1) ^ s else 0)) : ℤ) = 0 := by
    simp only [← mul_sum, e3, ← sum_mul, sum_alt_lt hj.le]
    by_cases h : Even j <;> simp [h]
  have e5 (f : ℕ → ℤ) : ∑ r ∈ range K, ∑ s ∈ range K, (if r = j then f s else 0)
      = ∑ s ∈ range K, f s := by
    rw [sum_comm]
    simp [hj]
  simp only [e, sum_add_distrib, sum_sub_distrib, e4, e5, e1, sum_ite_eq', mem_range, hj, ite_true,
    e2]
  ring

/-! ### Moving strands -/

/-- Split off the last strand. -/
theorem gauss_succ_last (K : ℕ) (g : ℕ → ℝ) :
    gauss (K + 1) g = gauss K g
      + ∑ j ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K, term g r s j K
      + ∑ j ∈ range K, ∑ k ∈ range K, term g j K k K := by
  have h1 (q r s) (hq : q ∈ range (K + 1)) : term g K q r s = 0 := by
    have := mem_range.1 hq
    exact ite_eq_right (by omega)
  have h2 (p q s) (hs : s ∈ range (K + 1)) : term g p q K s = 0 := by
    have := mem_range.1 hs
    exact ite_eq_right (by omega)
  have h3 (p r s) (hs : s ∈ range K) : term g p K r s = 0 := by
    have := mem_range.1 hs
    refine ite_eq_right ?_
    simp only [Linked, Precedes]
    omega
  have h4 : gauss (K + 1) g = ∑ p ∈ range K, ∑ q ∈ range (K + 1), ∑ r ∈ range K,
      ∑ s ∈ range (K + 1), term g p q r s := by
    rw [gauss, sum_range_succ, sum_eq_zero (s := range (K + 1)), add_zero]
    · refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
      rw [sum_range_succ, sum_eq_zero (s := range (K + 1)) (h2 p q), add_zero]
    · exact fun q hq ↦ sum_eq_zero fun r _ ↦ sum_eq_zero fun s _ ↦ h1 q r s hq
  have h5 (p) : ∑ r ∈ range K, ∑ s ∈ range K, term g p K r s = 0 :=
    sum_eq_zero fun r _ ↦ sum_eq_zero fun s hs ↦ h3 p r s hs
  rw [h4]
  simp only [sum_range_succ _ K, sum_add_distrib, h5, zero_add, gauss]
  congr 2
  exact (sum_congr rfl fun p _ ↦ sum_comm).trans sum_comm

/-- **Moving the base point.** The first strand can be moved to the end if `K + 1` is odd. -/
theorem gauss_shift (hK : Even K) {h : ℕ → ℝ} (h0 : h (K + 1) = h 0)
    (inj : ∀ i ≤ K, ∀ j ≤ K, h i = h j → i = j) :
    gauss (K + 1) h = gauss (K + 1) fun i ↦ h (i + 1) := by
  set g : ℕ → ℝ := fun i ↦ h (i + 1) with hg
  let u (j : ℕ) : ℤ := if h 0 < g j then 1 else 0
  have h1 (j) (hj : j ∈ range K) : g j ≠ h 0 := fun e ↦ by
    have := inj (j + 1) (mem_range.1 hj) 0 (Nat.zero_le _) e
    omega
  have hgK : g K = h 0 := h0
  have e1 (j) (hj : j ∈ range K) (r) (hr : r ∈ range K) (s) (hs : s ∈ range K) :
      cross (h 0) g j r s = term g r s j K
        + u j * (if r + 1 < s ∧ Meets j r s then (-1) ^ (j + r + s) else 0) := by
    have hj' := mem_range.1 hj
    have hs' := mem_range.1 hs
    by_cases h2 : r + 1 < s ∧ Meets j r s
    · have h3 : j + 1 < K := by
        have h3 := h2.2
        have := Nat.even_iff.1 hK
        simp only [Meets, Nat.even_iff] at h3
        omega
      have h4 : g r ≠ g s := fun e ↦ by
        have := inj (r + 1) (mem_range.1 hr) (s + 1) hs' e
        omega
      have e : (-1 : ℤ) ^ (r + s + j + K) = (-1) ^ (j + r + s) := by
        rw [pow_add _ _ K, hK.neg_one_pow, mul_one]
        congr 1
        ring
      simp only [cross, term, linked_last h2.1 hj' hs' hK, hgK, h2, h3, true_and, u, e, ite_true]
      rcases lt_or_gt_of_ne h4 with h5 | h5 <;> by_cases h6 : h 0 < g j <;>
        simp [h5, h5.not_gt, h6]
    · have h3 : ¬(r + 1 < s ∧ j + 1 < K ∧ Linked r s j K ∧ g r < g s ∧ g K < g j) := fun h4 ↦
        h2 ⟨h4.1, (linked_last h4.1 hj' hs' hK).1 h4.2.2.1⟩
      rw [cross, term, ite_eq_right h2, ite_eq_right h3, ite_eq_right (by tauto)]
      simp
  have e2 (j) (hj : j ∈ range K) (k) (hk : k ∈ range K) :
      twice (h 0) g j k = term g j K k K
        + u j * (if j < k ∧ Odd j ∧ Even k then 1 else 0)
        - u k * (if j < k ∧ Odd j ∧ Even k then 1 else 0) := by
    have hj' := mem_range.1 hj
    have hk' := mem_range.1 hk
    simp only [term, twice, linked_last_last hj' hk' hK, hgK]
    by_cases h2 : j < k ∧ Odd j ∧ Even k
    · have h3 : k + 1 < K := by
        have := Nat.even_iff.1 hK
        have := Nat.even_iff.1 h2.2.2
        omega
      have e : (-1 : ℤ) ^ (j + K + k + K) = -1 :=
        (((h2.2.1.add_even hK).add_even h2.2.2).add_even hK).neg_one_pow
      simp only [h2, h3, show j + 1 < K by omega, true_and, e, u, ite_true]
      rcases lt_or_gt_of_ne (h1 j hj) with h5 | h5 <;>
        rcases lt_or_gt_of_ne (h1 k hk) with h6 | h6 <;> simp [h5, h5.not_gt, h6, h6.not_gt]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right h2]
      simp
  have e3 : ∑ j ∈ range K, ∑ k ∈ range K, u k * (if j < k ∧ Odd j ∧ Even k then 1 else 0)
      = ∑ j ∈ range K, u j * ∑ k ∈ range K, (if k < j ∧ Odd k ∧ Even j then 1 else 0) := by
    rw [sum_comm]
    simp only [mul_sum]
  rw [gauss_succ, gauss_succ_last,
    sum_congr rfl fun j hj ↦ sum_congr rfl fun r hr ↦ sum_congr rfl fun s hs ↦ e1 j hj r hr s hs,
    sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ e2 j hj k hk]
  simp only [sum_add_distrib, sum_sub_distrib, e3]
  simp only [← mul_sum]
  rw [← sum_congr rfl fun j hj ↦ congrArg (u j * ·) (sum_linked hK (mem_range.1 hj))]
  simp only [mul_add, sum_add_distrib]
  ring

/-- The top strand can be removed from the formula if it is the first one. -/
theorem gauss_top {h : ℕ → ℝ} (top : ∀ j < K, h (j + 1) < h 0) :
    gauss (K + 1) h = gauss K fun i ↦ h (i + 1) := by
  rw [gauss_succ, sum_eq_zero, sum_eq_zero, add_zero, add_zero]
  · exact fun j hj ↦ sum_eq_zero fun k _ ↦
      ite_eq_right fun h1 ↦ h1.2.2.2.1.not_gt (top j (mem_range.1 hj))
  · exact fun j hj ↦ sum_eq_zero fun r _ ↦ sum_eq_zero fun s _ ↦
      ite_eq_right fun h1 ↦ h1.2.2.1.not_gt (top j (mem_range.1 hj))

/-- The bottom strand can be removed from the formula if it is the first one. -/
theorem gauss_bottom {h : ℕ → ℝ} (bottom : ∀ j < K, h 0 < h (j + 1)) :
    gauss (K + 1) h = gauss K fun i ↦ h (i + 1) := by
  have h1 : ∑ j ∈ range K, ∑ k ∈ range K, twice (h 0) (fun i ↦ h (i + 1)) j k = 0 :=
    sum_eq_zero fun j _ ↦ sum_eq_zero fun k hk ↦
      ite_eq_right fun h2 ↦ h2.2.2.2.2.not_gt (bottom k (mem_range.1 hk))
  have h2 : ∑ j ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K,
      cross (h 0) (fun i ↦ h (i + 1)) j r s = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun r _ ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun s hs ↦ ?_
    by_cases h3 : r + 1 < s ∧ h (s + 1) < h (r + 1)
    · refine Eq.trans ?_ (mul_eq_zero_of_right ((-1) ^ (r + s)) (sum_meets h3.1 (mem_range.1 hs)))
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [cross, h3, bottom j (mem_range.1 hj), true_and, and_true, mul_ite, mul_zero]
      exact if_congr Iff.rfl (by ring) rfl
    · exact sum_eq_zero fun j _ ↦ ite_eq_right (by tauto)
  rw [gauss_succ, h1, h2, add_zero, add_zero]

/-- **Removing two strands.** The first two strands can be removed from the formula if no other
height lies between theirs. -/
theorem gauss_drop {h : ℕ → ℝ} (h0 : ∀ j < K, h (j + 2) ≠ h 0)
    (h1 : ∀ j < K, h (j + 2) < h 1 ↔ h (j + 2) < h 0)
    (h2 : ∀ j < K, h 1 < h (j + 2) ↔ h 0 < h (j + 2)) :
    gauss (K + 2) h = gauss K fun i ↦ h (i + 2) := by
  let g (i : ℕ) : ℝ := h (i + 1)
  let f (i : ℕ) : ℝ := h (i + 2)
  let y (r s : ℕ) : ℤ := if r < s ∧ Even (r + s) ∧ h 0 < f r ∧ f s < h 0 then 1 else 0
  have e1 : ∑ j ∈ range (K + 1), ∑ r ∈ range (K + 1), ∑ s ∈ range (K + 1), cross (h 0) g j r s
      = ∑ j ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K, cross (h 0) g (j + 1) (r + 1) (s + 1)
        + ∑ j ∈ range K, ∑ s ∈ range K, cross (h 0) g (j + 1) 0 (s + 1) := by
    have h3 (r s) : cross (h 0) g 0 r s = 0 := ite_eq_right fun h4 ↦ by
      have := h4.2.1
      simp only [Meets, Nat.odd_iff] at this
      omega
    have h4 (j r) : cross (h 0) g j r 0 = 0 := ite_eq_right (by simp)
    simp only [sum_range_succ', h3, h4, sum_const_zero, add_zero, sum_add_distrib]
  have e2 : ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), twice (h 0) g j k
      = ∑ j ∈ range K, ∑ k ∈ range K, twice (h 0) g (j + 1) (k + 1) := by
    have h3 (k) : twice (h 0) g 0 k = 0 := ite_eq_right (by simp)
    have h4 (j) : twice (h 0) g j 0 = 0 := ite_eq_right (by simp)
    simp only [sum_range_succ', h3, h4, sum_const_zero, add_zero]
  have e3 (j) (hj : j ∈ range K) (k) (hk : k ∈ range K) : cross (h 0) g (j + 1) 0 (k + 1)
      + twice (h 0) g (j + 1) (k + 1) + twice (h 1) f j k = y j k := by
    have hj' := mem_range.1 hj
    have hk' := mem_range.1 hk
    have h3 : Meets (j + 1) 0 (k + 1) ↔ j < k ∨ j = k ∧ Odd k := by
      simp [Meets, Nat.even_add_one]
    have h4 : g (j + 1) = f j := rfl
    have h5 : g (k + 1) = f k := rfl
    have h6 : f k < g 0 ↔ f k < h 0 := h1 k hk'
    have h7 : h 1 < f j ↔ h 0 < f j := h2 j hj'
    have h8 : f k < h 1 ↔ f k < h 0 := h1 k hk'
    have h9 : (-1 : ℤ) ^ (j + 1 + 0 + (k + 1)) = (-1) ^ (j + k) := by ring
    simp only [cross, twice, y, h3, h4, h5, h6, h7, h8, h9, Nat.odd_add_one, Nat.even_add_one,
      ← Nat.not_even_iff_odd, not_not, Nat.add_lt_add_iff_right]
    clear h3 h4 h5 h6 h7 h8 h9
    by_cases h4 : h 0 < f j ∧ f k < h 0
    · have h5 : j ≠ k := fun e ↦ lt_asymm h4.1 (e ▸ h4.2)
      by_cases h6 : j < k
      · by_cases h7 : Even j <;> by_cases h8 : Even k <;>
          simp [h4, h6, h7, h8, show 0 < k by omega, Nat.even_add, neg_one_pow_eq_ite]
      · simp [h5, h6]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto),
        ite_eq_right (by tauto)]
      rfl
  have e4 (r) (hr : r ∈ range K) (s) (hs : s ∈ range K) :
      ∑ j ∈ range K, (cross (h 0) g (j + 1) (r + 1) (s + 1) + cross (h 1) f j r s) = -y r s := by
    have h3 (j) (hj : j ∈ range K) :
        cross (h 0) g (j + 1) (r + 1) (s + 1) + cross (h 1) f j r s
        = (if j = r then (if r + 1 < s ∧ Even (r + s) ∧ f s < f r ∧ h 0 < f r then -1 else 0)
            else 0)
          + (if j = s then (if r + 1 < s ∧ Even (r + s) ∧ f s < f r ∧ h 0 < f s then 1 else 0)
            else 0) := by
      have h4 : g (j + 1) = f j := rfl
      have h5 : g (r + 1) = f r := rfl
      have h6 : g (s + 1) = f s := rfl
      have h7 : h 1 < f j ↔ h 0 < f j := h2 j (mem_range.1 hj)
      have h9 : (-1 : ℤ) ^ (j + 1 + (r + 1) + (s + 1)) = -(-1) ^ (j + r + s) := by ring
      simp only [cross, h4, h5, h6, h7, h9, Nat.add_lt_add_iff_right]
      clear h4 h5 h6 h7 h9
      by_cases h4 : r + 1 < s ∧ h 0 < f j ∧ f s < f r
      · simp only [h4, true_and, and_true, Meets, Nat.odd_add_one, Nat.even_add_one,
          ← Nat.not_even_iff_odd, not_not, Nat.add_lt_add_iff_right,
          Nat.add_right_cancel_iff]
        rcases lt_trichotomy j r with h5 | rfl | h5
        · simp [h5.not_gt, h5.ne, show j ≠ s by omega]
        · by_cases h7 : Even j <;> by_cases h8 : Even s <;>
            simp [h4, h7, h8, show j ≠ s by omega, Nat.even_add, neg_one_pow_eq_ite]
        · rcases lt_trichotomy j s with h6 | rfl | h6
          · simp [h5, h6, h5.ne', h6.ne]
          · by_cases h7 : Even j <;> by_cases h8 : Even r <;>
              simp [h4, h7, h8, h5.ne', Nat.even_add, neg_one_pow_eq_ite]
          · simp [h6.not_gt, h5.ne', h6.ne']
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
        split_ifs <;> first | rfl | (subst_vars; tauto)
    rw [sum_congr rfl h3, sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hr, ite_eq_left hs]
    by_cases h4 : r < s ∧ Even (r + s)
    · have h5 : r + 1 < s := by
        have := Nat.even_iff.1 h4.2
        omega
      simp only [y, h4, h5, true_and]
      rcases lt_or_gt_of_ne (h0 s (mem_range.1 hs)) with h6 | h6
      · by_cases h7 : h 0 < f r
        · simp [f, h6, h7, h6.not_gt, h6.trans h7]
        · simp [f, h6.not_gt, h7]
      · by_cases h7 : f s < f r
        · simp [f, h6, h6.not_gt, h7, h6.trans h7]
        · simp [f, h6.not_gt, h7]
    · rw [ite_eq_right fun h5 ↦ h4 ⟨by omega, h5.2.1⟩, ite_eq_right fun h5 ↦ h4 ⟨by omega, h5.2.1⟩,
        show y r s = 0 from ite_eq_right (by tauto)]
      rfl
  have e5 : ∑ j ∈ range K, ∑ r ∈ range K, ∑ s ∈ range K,
      (cross (h 0) g (j + 1) (r + 1) (s + 1) + cross (h 1) f j r s)
      = -∑ r ∈ range K, ∑ s ∈ range K, y r s := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun s hs ↦ e4 r hr s hs
  have e6 := sum_congr (M := ℤ) rfl fun j hj ↦ sum_congr rfl fun k hk ↦ e3 j hj k hk
  simp only [sum_add_distrib] at e5 e6
  rw [gauss_succ, gauss_succ, e1, e2]
  change gauss K f + _ + _ + _ + _ = _
  linear_combination e5 + e6

end Petal
