-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourDefinitions
public import GraphRegular

/-!
# The definitions of the statements and those of the proofs

The other files describe a crossing by its first coordinate and by slopes. Here the crossing is given by
its position on a segment and by determinants. Both agree on segments whose ends have different first
coordinates.
-/

@[expose] public section

namespace KnottedTours

open PlaneNull TourObservable EightTrials CassonGauss

variable {p q r s : Space}

private theorem det_slope (hp : p 0 ≠ q 0) (hr : r 0 ≠ s 0) :
    det (q - p) (s - r) = (q 0 - p 0) * (s 0 - r 0) * (PlaneNull.slope (r, s) - PlaneNull.slope (p, q)) := by
  have h₁ := sub_ne_zero.mpr hp.symm
  have h₂ := sub_ne_zero.mpr hr.symm
  simp only [det, PlaneNull.slope, PiLp.sub_apply]
  field_simp

/-- The first coordinate of the crossing. -/
theorem cut_time (hp : p 0 ≠ q 0) (hr : r 0 ≠ s 0) (h : PlaneNull.slope (p, q) ≠ PlaneNull.slope (r, s)) :
    cut (p, q) (r, s) = p 0 + time p q r s * (q 0 - p 0) := by
  have h₁ := sub_ne_zero.mpr hp.symm
  have h₂ := sub_ne_zero.mpr hr.symm
  have h₃ := sub_ne_zero.mpr h
  have h₄ := sub_ne_zero.mpr h.symm
  have e : det (r - p) (s - r) = (s 0 - r 0) * ((r 0 - p 0) * PlaneNull.slope (r, s) - (r 1 - p 1)) := by
    simp only [det, PlaneNull.slope, PiLp.sub_apply]
    field_simp
  rw [time, det_slope hp hr, e, cut, div_eq_iff h₃]
  simp only [intercept]
  field_simp
  ring

theorem cut_symm (e f : Segment) : cut e f = cut f e := by
  rw [cut, cut, ← neg_sub (intercept e), ← neg_sub (PlaneNull.slope f), neg_div_neg_eq]

private theorem mem_iff {a b t : ℝ} (h : a ≠ b) :
    t ∈ Set.Ioo (0 : ℝ) 1 ↔ min a b < a + t * (b - a) ∧ a + t * (b - a) < max a b := by
  rcases h.lt_or_gt with hl | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le, Set.mem_Ioo]
    constructor
    · rintro ⟨h₀, h₁⟩; constructor <;> nlinarith
    · rintro ⟨h₀, h₁⟩; constructor <;> by_contra! hh <;> nlinarith
  · rw [min_eq_right hl.le, max_eq_left hl.le, Set.mem_Ioo]
    constructor
    · rintro ⟨h₀, h₁⟩; constructor <;> nlinarith
    · rintro ⟨h₀, h₁⟩; constructor <;> by_contra! hh <;> nlinarith

private theorem height_depth (hp : p 0 ≠ q 0) (hr : r 0 ≠ s 0) (h : PlaneNull.slope (p, q) ≠ PlaneNull.slope (r, s)) :
    height p q r s = PlaneNull.depth (p, q) (cut (p, q) (r, s)) := by
  have h₁ := sub_ne_zero.mpr hp.symm
  rw [cut_time hp hr h, height, PlaneNull.depth, depthSlope]
  field_simp
  ring

/-- The two descriptions of a directed crossing agree. -/
theorem overSign_eq (hp : p 0 ≠ q 0) (hr : r 0 ≠ s 0) :
    overSign p q r s = signed (p, q) (r, s) := by
  classical
  by_cases h : PlaneNull.slope (p, q) = PlaneNull.slope (r, s)
  · have hd : time p q r s = 0 := by rw [time, det_slope hp hr, h, sub_self, mul_zero, div_zero]
    rw [overSign, ite_eq_right (fun hc => by simpa [hd] using hc.1.1.1), signed,
      ite_eq_right (fun hc => hc.1.2.2 h)]
  have hc : Crosses p q r s ∧ height r s p q < height p q r s ↔
      good (p, q) (r, s) ∧ PlaneNull.over (p, q) (r, s) := by
    have hg : good (p, q) (r, s) := ⟨hp, hr, h⟩
    have ha := mem_iff (t := time p q r s) hp
    have hb := mem_iff (t := time r s p q) hr
    rw [← cut_time hp hr h] at ha
    rw [← cut_time hr hp (Ne.symm h), cut_symm] at hb
    rw [Crosses, ha, hb, height_depth hp hr h, height_depth hr hp (Ne.symm h), cut_symm (r, s)]
    change _ ↔ _ ∧ (max (min (p 0) (q 0)) (min (r 0) (s 0)) < cut (p, q) (r, s) ∧
      cut (p, q) (r, s) < min (max (p 0) (q 0)) (max (r 0) (s 0)) ∧ _)
    rw [max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩; exact ⟨hg, ⟨a, c⟩, ⟨b, d⟩, e⟩
    · rintro ⟨-, ⟨a, c⟩, ⟨b, d⟩, e⟩; exact ⟨⟨⟨a, b⟩, c, d⟩, e⟩
  rw [overSign, signed]
  by_cases hx : Crosses p q r s ∧ height r s p q < height p q r s
  · rw [ite_eq_left hx, ite_eq_left (hc.mp hx), det_slope hp hr]
    rcases hp.lt_or_gt with a | a <;> rcases hr.lt_or_gt with b | b <;>
      rcases (Ne.lt_or_gt h) with c | c <;>
      simp only [sign, a, b, c, a.not_gt, b.not_gt, c.not_gt, ite_true, ite_false]
    · rw [ite_eq_left (by have := sub_pos.mpr a; have := sub_pos.mpr b; have := sub_pos.mpr c; positivity)]; rfl
    · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)))]; rfl
    · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)))]; rfl
    · rw [ite_eq_left (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith))]; rfl
    · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)))]; rfl
    · rw [ite_eq_left (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith))]; rfl
    · rw [ite_eq_left (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith))]; rfl
    · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)))]; rfl
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hc.mpr h))]

/-- The order of two crossings on one side is that of their time stamps. -/
theorem stamp_lt (hp : p 0 ≠ q 0) (a b : ℝ) :
    stamp (p, q) (p 0 + a * (q 0 - p 0)) < stamp (p, q) (p 0 + b * (q 0 - p 0)) ↔ a < b := by
  rcases hp.lt_or_gt with h | h
  · simp only [stamp, ite_eq_left h]
    rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right (sub_pos.mpr h)]
  · simp only [stamp, ite_eq_right h.not_gt]
    rw [neg_lt_neg_iff, add_lt_add_iff_left, mul_lt_mul_right_of_neg (sub_neg.mpr h)]

theorem successor_eq {n : ℕ} [NeZero n] (i : Fin n) : successor i = i + 1 := by
  apply Fin.ext
  have hi := i.isLt
  rw [successor, Fin.val_add_eq_ite, Fin.val_one']
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> first | rfl | omega | (show (0 : ℕ) = _; omega)
  · have : n = 1 := le_antisymm h (NeZero.pos n)
    subst this
    split_ifs <;> omega

/-- Four indices as a function on `Fin 4`. -/
def tuple (α : Type*) : (α × α × α × α) ≃ (Fin 4 → α) where
  toFun z := ![z.1, z.2.1, z.2.2.1, z.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- The formula of Polyak and Viro as written in the statements is the sum of the other files. -/
theorem gauss_eq {n : ℕ} [NeZero n] (y : Fin n → Space) (h : ∀ i, y i 0 ≠ y (i + 1) 0) :
    gauss y = arrows y := by
  classical
  rw [arrows, ← (tuple (Fin n)).sum_comp]
  simp only [Fintype.sum_prod_type, gauss]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have e (a : Fin n) : (y (edge 1 a).1, y (edge 1 a).2) = (y a, y (a + 1)) := by
    rw [edge, successor_eq]; rfl
  simp only [contribution, e]
  change _ = hitPair ![i, j, k, l] (event (y k, y (k + 1)) (y i, y (i + 1)))
    (event (y j, y (j + 1)) (y l, y (l + 1)))
  rw [overSign_eq (h k) (h i), overSign_eq (h j) (h l), hitPair]
  by_cases h₁ : signed (y k, y (k + 1)) (y i, y (i + 1)) = 0
  · simp [event, h₁]
  by_cases h₂ : signed (y j, y (j + 1)) (y l, y (l + 1)) = 0
  · simp [event, h₂]
  have ne {e f : Segment} (hh : signed e f ≠ 0) : PlaneNull.slope e ≠ PlaneNull.slope f := by
    intro hs
    exact hh (by rw [signed, ite_eq_right (fun hc => hc.1.2.2 hs)])
  have s₁ := ne h₁
  have s₂ := ne h₂
  have key : (Before y i k j l ∧ Before y j l k i ∧ Before y k i l j) ↔
      interleaved ![i, j, k, l] (event (y k, y (k + 1)) (y i, y (i + 1)))
        (event (y j, y (j + 1)) (y l, y (l + 1))) := by
    have step {a b : Fin n} {u v : ℝ} {c d : Fin n}
        (hu : u = y a 0 + time (y a) (y (a + 1)) (y c) (y (c + 1)) * (y (a + 1) 0 - y a 0))
        (hv : v = y b 0 + time (y b) (y (b + 1)) (y d) (y (d + 1)) * (y (b + 1) 0 - y b 0)) :
        Before y a c b d ↔
          (toLex (a, (toLex (0, stamp (y a, y (a + 1)) u) : Time)) : Fin n ×ₗ Time) <
            toLex (b, (toLex (0, stamp (y b, y (b + 1)) v) : Time)) := by
      rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, Before]
      simp only [lt_self_iff_false, true_and, false_or]
      refine or_congr Iff.rfl (and_congr_right ?_)
      rintro rfl
      rw [hu, hv, stamp_lt (h a)]
    have c₁ := cut_time (h k) (h i) s₁
    have c₁' := (cut_symm (y k, y (k + 1)) (y i, y (i + 1))).trans (cut_time (h i) (h k) s₁.symm)
    have c₂ := cut_time (h j) (h l) s₂
    have c₂' := (cut_symm (y j, y (j + 1)) (y l, y (l + 1))).trans (cut_time (h l) (h j) s₂.symm)
    rw [step c₁' c₂, step c₂ c₁, step c₁ c₂']
    rfl
  by_cases hb : Before y i k j l ∧ Before y j l k i ∧ Before y k i l j
  · rw [ite_eq_left hb, ite_eq_left (key.mp hb)]; rfl
  · rw [ite_eq_right hb, ite_eq_right (fun hh => hb (key.mpr hh))]

end KnottedTours
