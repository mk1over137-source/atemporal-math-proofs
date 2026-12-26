-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import TourDefinitions

/-!
# The formula of Polyak and Viro on two polygons

The corners have integer coordinates. The same definitions over the rational numbers can be evaluated,
and the values are carried to the real numbers.
-/

@[expose] public section

namespace KnottedTours

/-- A point with rational coordinates. -/
abbrev RatSpace := Fin 3 → ℚ

namespace RatSpace

/-- See `KnottedTours.det`. -/
def det (u v : RatSpace) : ℚ := u 0 * v 1 - u 1 * v 0

/-- See `KnottedTours.time`. -/
def time (p q r s : RatSpace) : ℚ := det (r - p) (s - r) / det (q - p) (s - r)

/-- See `KnottedTours.Crosses`. -/
def Crosses (p q r s : RatSpace) : Prop :=
  (0 < time p q r s ∧ time p q r s < 1) ∧ 0 < time r s p q ∧ time r s p q < 1

instance (p q r s : RatSpace) : Decidable (Crosses p q r s) := by unfold Crosses; infer_instance

/-- See `KnottedTours.height`. -/
def height (p q r s : RatSpace) : ℚ := p 2 + time p q r s * (q 2 - p 2)

/-- See `KnottedTours.overSign`. -/
def overSign (p q r s : RatSpace) : ℤ :=
  if Crosses p q r s ∧ height r s p q < height p q r s then
    if 0 < det (q - p) (s - r) then 1 else -1
  else 0

variable {n : ℕ} [NeZero n]

/-- See `KnottedTours.Before`. -/
def Before (y : Fin n → RatSpace) (i k j l : Fin n) : Prop :=
  i < j ∨ i = j ∧
    time (y i) (y (i + 1)) (y k) (y (k + 1)) < time (y j) (y (j + 1)) (y l) (y (l + 1))

instance (y : Fin n → RatSpace) (i k j l : Fin n) : Decidable (Before y i k j l) := by
  unfold Before; infer_instance

/-- See `KnottedTours.gauss`. -/
def gauss (y : Fin n → RatSpace) : ℤ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if Before y i k j l ∧ Before y j l k i ∧ Before y k i l j then
    overSign (y k) (y (k + 1)) (y i) (y (i + 1)) * overSign (y j) (y (j + 1)) (y l) (y (l + 1))
    else 0

/-- See `KnottedTours.RegularDiagram`. -/
def Regular (y : Fin n → RatSpace) : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (y j - y i) (y k - y i) ≠ 0) ∧
  (∀ i j, Crosses (y i) (y (i + 1)) (y j) (y (j + 1)) →
    height (y i) (y (i + 1)) (y j) (y (j + 1)) ≠ height (y j) (y (j + 1)) (y i) (y (i + 1))) ∧
  ∀ i j k, j ≠ k → Crosses (y i) (y (i + 1)) (y j) (y (j + 1)) →
    Crosses (y i) (y (i + 1)) (y k) (y (k + 1)) →
    time (y i) (y (i + 1)) (y j) (y (j + 1)) ≠ time (y i) (y (i + 1)) (y k) (y (k + 1))

instance (y : Fin n → RatSpace) : Decidable (Regular y) := by unfold Regular; infer_instance

/-- The real point with the same coordinates. -/
noncomputable def real (p : RatSpace) : Space := WithLp.toLp 2 fun i => (p i : ℝ)

theorem det_real (p q r s : RatSpace) :
    KnottedTours.det (real q - real p) (real s - real r) = (det (q - p) (s - r) : ℚ) := by
  simp [KnottedTours.det, det, real]

theorem time_real (p q r s : RatSpace) :
    KnottedTours.time (real p) (real q) (real r) (real s) = (time p q r s : ℚ) := by
  rw [KnottedTours.time, det_real, det_real, time, Rat.cast_div]

theorem height_real (p q r s : RatSpace) :
    KnottedTours.height (real p) (real q) (real r) (real s) = (height p q r s : ℚ) := by
  rw [KnottedTours.height, time_real, height]
  simp [real]

theorem crosses_real (p q r s : RatSpace) :
    KnottedTours.Crosses (real p) (real q) (real r) (real s) ↔ Crosses p q r s := by
  simp only [KnottedTours.Crosses, Crosses, time_real, Set.mem_Ioo]
  norm_cast

theorem overSign_real (p q r s : RatSpace) :
    KnottedTours.overSign (real p) (real q) (real r) (real s) = overSign p q r s := by
  simp only [KnottedTours.overSign, overSign, crosses_real, height_real, det_real, Rat.cast_lt,
    Rat.cast_pos]

theorem gauss_real (y : Fin n → RatSpace) :
    KnottedTours.gauss (fun i => real (y i)) = gauss y := by
  simp only [KnottedTours.gauss, gauss, KnottedTours.Before, Before, overSign_real, time_real,
    Rat.cast_lt]
  congr!

theorem regular_real {y : Fin n → RatSpace} (h : Regular y) :
    RegularDiagram fun i => real (y i) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  constructor
  · intro i j k hn
    rw [det_real]
    simp at hn
    exact_mod_cast h₁ i j k (by grind) (by grind) (by grind)
  · intro i j hc
    rw [height_real, height_real]
    exact_mod_cast h₂ i j ((crosses_real _ _ _ _).mp hc)
  · intro i j k hjk hj hk
    rw [time_real, time_real]
    exact_mod_cast h₃ i j k hjk ((crosses_real _ _ _ _).mp hj) ((crosses_real _ _ _ _).mp hk)

/-- See `KnottedTours.trefoil`. -/
def trefoil : Fin 6 → RatSpace :=
  ![![1, -3, 0], ![1, -1, -1], ![-2, 1, -1], ![2, -2, -3], ![0, -3, 2], ![-1, 2, -2]]

/-- See `KnottedTours.figureEight`. -/
def figureEight : Fin 7 → RatSpace :=
  ![![4, -2, 2], ![-1, 1, -3], ![1, -2, 4], ![3, -1, 0], ![2, -1, 3], ![-3, 0, -3], ![-3, 1, 1]]

theorem trefoil_real : KnottedTours.trefoil = fun i => real (trefoil i) := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [KnottedTours.trefoil, trefoil, real]

theorem figureEight_real : KnottedTours.figureEight = fun i => real (figureEight i) := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [KnottedTours.figureEight, figureEight, real]

theorem trefoil_value : Regular trefoil ∧ gauss trefoil = 1 := by decide +kernel

theorem figureEight_value : Regular figureEight ∧ gauss figureEight = -1 := by decide +kernel

end RatSpace

/-- See `Solution.lean`. -/
theorem examples' : RegularDiagram trefoil ∧ gauss trefoil = 1 ∧
    RegularDiagram figureEight ∧ gauss figureEight = -1 := by
  rw [RatSpace.trefoil_real, RatSpace.figureEight_real, RatSpace.gauss_real, RatSpace.gauss_real]
  exact ⟨RatSpace.regular_real RatSpace.trefoil_value.1, RatSpace.trefoil_value.2,
    RatSpace.regular_real RatSpace.figureEight_value.1, RatSpace.figureEight_value.2⟩

end KnottedTours
