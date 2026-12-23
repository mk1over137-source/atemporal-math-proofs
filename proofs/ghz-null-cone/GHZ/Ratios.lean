/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockLeg
public import GHZ.BlockEstimate

/-! Ordered complementary columns and retained amplitude, including zero ratios. -/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace
namespace ThreeLabel.Ternary
open Binary
noncomputable section

/-- A normalized row written relative to its distinguished entry. -/
structure Row (x y z : ℂ) (u : Bool → ℂ) (r : ℝ) : Prop where
  unit : unitPair u
  range : r ∈ Set.Icc (0 : ℝ) 1
  scale : ‖z‖ ^ 2 * (1 + r ^ 2) = 1
  left : x = z * (r : ℂ) * conj (u false)
  right : y = z * (r : ℂ) * conj (u true)

/-- Factor the complementary entries, treating a vanishing pair separately. -/
theorem factor_row {x y z : ℂ} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 1)
    (hz : 1 / 2 < ‖z‖ ^ 2) : ∃ u r, Row x y z u r := by
  have hz' : 0 < ‖z‖ := by nlinarith [norm_nonneg z]
  by_cases h0 : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0
  · have hx : x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y‖])
    have hy : y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x‖])
    refine ⟨fun i => if i then 0 else 1, 0, ?_⟩
    constructor
    · simp [unitPair]
    · exact ⟨le_rfl, zero_le_one⟩
    · rw [h0, zero_add] at h
      simp [h]
    · simp [hx]
    · simp [hy]
  let s := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
  have hs2 : s ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  let r := s / ‖z‖
  have hr : 0 < r := div_pos hs hz'
  have hzr : ‖z‖ * r = s := mul_div_cancel₀ _ hz'.ne'
  let d := z * (r : ℂ)
  have hd : ‖d‖ = s := by
    unfold d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, hzr]
  have hd0 : d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ hs)
  refine ⟨fun i => conj ((if i then y else x) / d), r, ?_⟩
  constructor
  · simp only [unitPair, Bool.false_eq_true, ite_false, ite_true, RCLike.norm_conj,
      norm_div, hd, div_pow, ← add_div, ← hs2, div_self (pow_ne_zero 2 hs.ne')]
  · refine ⟨hr.le, (div_le_one hz').mpr ?_⟩
    apply (sq_le_sq₀ hs.le hz'.le).mp
    linarith
  · have he := congrArg (fun a : ℝ => a ^ 2) hzr
    rw [mul_pow] at he
    linarith
  · simp only [Bool.false_eq_true, ite_false, starRingEnd_self_apply]
    exact (mul_div_cancel₀ x hd0).symm
  · simp only [ite_true, starRingEnd_self_apply]
    exact (mul_div_cancel₀ y hd0).symm

/-- Apply the row factorization after ordering the columns. -/
theorem matrix_row (U : U3) (i : Fin 3) {a b c : Fin 3}
    (h : Layout a b c) (hz : 1 / 2 < ‖U i c‖ ^ 2) :
    ∃ u r, Row (U i a) (U i b) (U i c) u r := by
  apply factor_row _ hz
  rw [← h.1 (fun d => ‖U i d‖ ^ 2), row_energy]

/-- Reverse the two complementary coordinates. -/
def flipPair (u : Bool → ℂ) (i : Bool) : ℂ := u (!i)

/-- Swapping the two coordinates preserves the row scale and normalization. -/
theorem Row.flip {x y z : ℂ} {u : Bool → ℂ} {r : ℝ} (h : Row x y z u r) :
    Row y x z (flipPair u) r := by
  refine ⟨?_, h.range, h.scale, h.right, h.left⟩
  change ‖u true‖ ^ 2 + ‖u false‖ ^ 2 = 1
  rw [add_comm]
  exact h.unit

variable {U V W : U3} {a b c : Fin 3} {u v w : Bool → ℂ} {r q s : ℝ}

/-- Three rows sharing a column order with the larger product modulus first. -/
structure Factors (U V W : U3) (a b c : Fin 3) (u v w : Bool → ℂ) (r q s : ℝ) : Prop where
  layout : Layout a b c
  x : Row (U 2 a) (U 2 b) (U 2 c) u r
  y : Row (V 2 a) (V 2 b) (V 2 c) v q
  z : Row (W 0 a) (W 0 b) (W 0 c) w s
  ordered : ‖⟪pureCube u v w, high⟫_ℂ‖ ≤ ‖⟪pureCube u v w, low⟫_ℂ‖

/-- Choose the common dominant column and order the two remaining columns. -/
theorem factors_exist (hp : 1 / 2 < retained U V W) :
    ∃ a b c u v w r q s, Factors U V W a b c u v w r q s := by
  obtain ⟨c, hx, hy, hz⟩ := common_column U V W 2 2 0 hp
  obtain ⟨a, b, hl⟩ := layout_exists c
  obtain ⟨u, r, hu⟩ := matrix_row U 2 hl hx
  obtain ⟨v, q, hv⟩ := matrix_row V 2 hl hy
  obtain ⟨w, s, hw⟩ := matrix_row W 0 hl hz
  rcases le_total ‖⟪pureCube u v w, high⟫_ℂ‖ ‖⟪pureCube u v w, low⟫_ℂ‖ with h | h
  · exact ⟨a, b, c, u, v, w, r, q, s, hl, hu, hv, hw, h⟩
  · refine ⟨b, a, c, flipPair u, flipPair v, flipPair w, r, q, s, layout_swap hl,
      hu.flip, hv.flip, hw.flip, ?_⟩
    simpa [low, high, EuclideanSpace.inner_single_right, pureCube, flipPair] using h

/-- Product of the squared moduli in the selected column. -/
def scale (U V W : U3) (c : Fin 3) : ℝ :=
  ‖U 2 c‖ ^ 2 * ‖V 2 c‖ ^ 2 * ‖W 0 c‖ ^ 2

/-- Multiply the three row normalizations. -/
theorem scale_eq (h : Factors U V W a b c u v w r q s) :
    scale U V W c * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + s ^ 2)) = 1 := by
  unfold scale
  calc
    _ = (‖U 2 c‖ ^ 2 * (1 + r ^ 2)) * (‖V 2 c‖ ^ 2 * (1 + q ^ 2)) *
        (‖W 0 c‖ ^ 2 * (1 + s ^ 2)) := by ring
    _ = 1 := by rw [h.x.scale, h.y.scale, h.z.scale, one_mul, one_mul]

/-- Express the retained mass through the two corners of the product tensor. -/
theorem retained_eq (h : Factors U V W a b c u v w r q s) :
    retained U V W = scale U V W c * ‖1 + ((r * q * s : ℝ) : ℂ) *
      (⟪pureCube u v w, low⟫_ℂ + ⟪pureCube u v w, high⟫_ℂ)‖ ^ 2 := by
  have e : diagEntry U V W 2 2 0 = U 2 c * V 2 c * W 0 c *
      (1 + ((r * q * s : ℝ) : ℂ) * (⟪pureCube u v w, low⟫_ℂ + ⟪pureCube u v w, high⟫_ℂ)) := by
    unfold diagEntry
    rw [h.layout.2, h.x.left, h.x.right, h.y.left, h.y.right, h.z.left, h.z.right]
    simp [low, high, EuclideanSpace.inner_single_right, pureCube]
    ring
  unfold retained scale
  rw [e, norm_mul, mul_pow, norm_mul, mul_pow, norm_mul, mul_pow]

/-- The three minors send the recovered tensor to the complementary block.
Each omitted column contributes one minus sign. The four forbidden entries
therefore control the scaled squared distance. -/
theorem block_estimate (h : Factors U V W a b c u v w r q s) :
    scale U V W c *
      Metric.infDist (low + high - ((r * q * s : ℝ) : ℂ) • pureCube u v w)
        unitaryPositive ^ 2 ≤ blockLoss U V W := by
  have rows : Layout 0 1 2 := by
    constructor <;> intro f <;> norm_num [Fin.sum_univ_succ] <;> ring
  have last : Layout 1 2 0 := by
    constructor <;> intro f <;> norm_num [Fin.sum_univ_succ] <;> ring
  let X := low + high - ((r * q * s : ℝ) : ℂ) • pureCube u v w
  have entry (i j k : Bool) :
      act (minor2 U 0 1 a b) (minor2 V 0 1 a b) (minor2 W 1 2 a b) X (i, j, k) =
        diagEntry U V W (if i then 1 else 0) (if j then 1 else 0) (if k then 2 else 1) := by
    unfold X
    rw [act_corners, diagEntry, h.layout.2,
      missing_entry U h.layout h.x.left h.x.right
        (i := if i then 1 else 0) (by split <;> decide),
      missing_entry V h.layout h.y.left h.y.right
        (i := if j then 1 else 0) (by split <;> decide),
      missing_entry W h.layout h.z.left h.z.right
        (i := if k then 2 else 1) (by split <;> decide)]
    simp [minor2]
    ring
  simpa only [entry, Bool.false_eq_true, ite_false, ite_true, scale, blockLoss] using
    discarded_distance (minor_lower U rows h.layout) (minor_lower V rows h.layout)
      (minor_lower W last h.layout) X

/-- The specified forbidden pattern loses at least one half for all unitary triples. -/
theorem pattern_loss (U V W : U3) : 1 / 2 ≤ loss U V W := by
  apply concrete_loss (slice_bound U V W)
  intro hp
  obtain ⟨a, b, c, u, v, w, r, q, s, h⟩ := factors_exist hp
  refine ⟨u, v, w, r, q, s, r * q * s, scale U V W c, h.x.unit, h.y.unit, h.z.unit, h.ordered,
    h.x.range, h.y.range, h.z.range, rfl, scale_eq h, retained_eq h, ?_⟩
  rw [loss_eq, ← unitaryPositive_eq]
  exact add_le_add_right (block_estimate h) _

end
end ThreeLabel.Ternary
