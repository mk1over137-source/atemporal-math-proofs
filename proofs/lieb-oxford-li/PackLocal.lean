module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Connected
public import Interaction

@[expose] public section

/-!
## Rescaled oscillation and the reciprocal-radius test in Section 5

All integrals in this file use ordinary volume with the constant explicit.
We use the real operator norm of the derivative of a scalar function.
-/
noncomputable section
open Set MeasureTheory Metric Filter Topology
namespace Neumann

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Theorem 1 specialized to globally Lipschitz tests. -/
def PackBound (b B : ℝ) : Prop :=
  ∀ (f : V → ℝ) (L : ℝ) (v w : V),
    (∀ x y, |f x - f y| ≤ L * dist x y) → 0 < L → ‖v‖ ≤ b → ‖w‖ ≤ b →
    0 < f v - f w → f v - f w < 4*L*(B-b) →
    (f v - f w)^3 ≤ (8*L + 3/4 * offset B b * (f v - f w)) *
      (3/(4*Real.pi) * ∫ x in ball (0 : V) B, ‖fderiv ℝ f x‖ ^ 2)

/-- Radius in coordinates centered at `y` and rescaled by its local radius. -/
def packRadius (r : V → ℝ) (y x : V) : ℝ := r (y + r y • x) / r y

/-- Range of the rescaled radius on the closed comparison ball. -/
def packOsc (r : V → ℝ) (b : ℝ) (y : V) : ℝ :=
  sSup (packRadius r y '' closedBall 0 b) - sInf (packRadius r y '' closedBall 0 b)

/-- Reciprocal after projecting a scalar onto the interval from `a` to `a+t`. -/
def packClip (a t s : ℝ) : ℝ := (min (max s a) (a+t))⁻¹

/-- Clipped reciprocal of the rescaled radius used as a local test function. -/
def packTest (r : V → ℝ) (y : V) (a t : ℝ) (x : V) : ℝ :=
  packClip a t (packRadius r y x)

/-- Neighborhood of `y` where the radius stays within relative tolerance `e`. -/
def packBand (r : V → ℝ) (y : V) (B e : ℝ) :=
  {x | ‖x-y‖ ≤ B*r y ∧ (1-e)*r y ≤ r x ∧ r x ≤ (1+e)*r y}

/-- Squared operator norm of the derivative of the reciprocal radius. -/
def packDensity (r : V → ℝ) (x : V) := ‖fderiv ℝ (fun z => (r z)⁻¹) x‖ ^ 2

variable {r : V → ℝ} {a t b B e : ℝ} {x y : V}

theorem packRadius_continuous (hr : Continuous r) (hr0 : ∀ z, 0 < r z) :
    Continuous (fun z : V × V => packRadius r z.1 z.2) :=
  (hr.comp (continuous_fst.add ((hr.comp continuous_fst).smul continuous_snd))).div
    (hr.comp continuous_fst) (fun z => (hr0 z.1).ne')

theorem packOsc_continuous (hr : Continuous r) (hr0 : ∀ z, 0 < r z) (b : ℝ) :
    Continuous (packOsc r b) := by
  have hc : Continuous ↿(packRadius r) := packRadius_continuous hr hr0
  exact ((isCompact_closedBall 0 b).continuous_sSup hc).sub
    ((isCompact_closedBall 0 b).continuous_sInf hc)

theorem packOsc_nonneg (hr : Continuous r) (hr0 : ∀ z, 0 < r z) (hb : 0 < b) (y : V) :
    0 ≤ packOsc r b y := by
  have h0 : (0 : V) ∈ closedBall 0 b := mem_closedBall_self hb.le
  have hc := ((packRadius_continuous hr hr0).comp
    (continuous_const (y := y) |>.prodMk (continuous_id' (X := V))))
  have h' : Continuous (packRadius r y) := hc
  have hk := (isCompact_closedBall 0 b).image h'
  exact sub_nonneg.mpr (csInf_le_csSup
    ((Set.nonempty_of_mem h0).image _) hk.bddBelow hk.bddAbove)

/-- The span computed on a fixed ball represents exactly the scaled
oscillation on the moving physical ball. -/
theorem packOsc_eq (hy : 0 < r y) (b : ℝ) :
    packOsc r b y =
      sSup ((fun z => r z / r y) '' closedBall y (b*r y)) -
        sInf ((fun z => r z / r y) '' closedBall y (b*r y)) := by
  have him : packRadius r y '' closedBall 0 b =
      (fun z => r z / r y) '' closedBall y (b*r y) := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨y + r y • z, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hy.le, mul_comm]
      rw [mem_closedBall, dist_zero_right] at hz
      exact mul_le_mul_of_nonneg_right hz hy.le
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(r y)⁻¹ • (z-y), ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hy.le,
          inv_mul_le_iff₀ hy, mul_comm]
        rwa [mem_closedBall, dist_eq_norm] at hz
      · rw [packRadius, smul_inv_smul₀ hy.ne', add_sub_cancel]
  rw [packOsc, him]

theorem packEndpoints (hr : Continuous r) (hr0 : ∀ z, 0 < r z) (hb : 0 < b)
    (ht : 0 < t) (htd : t ≤ packOsc r b y) :
    ∃ a : ℝ, ∃ v w : V, 0 < a ∧ a ≤ 1 ∧ 1 ≤ a+t ∧ ‖v‖ ≤ b ∧ ‖w‖ ≤ b ∧
      packRadius r y v = a ∧ packRadius r y w = a+t := by
  have hc : Continuous (packRadius r y) := (packRadius_continuous hr hr0).comp
    (continuous_const.prodMk continuous_id')
  have h0 : (0 : V) ∈ closedBall 0 b := mem_closedBall_self hb.le
  have h0eq : packRadius r y 0 = 1 := by simp [packRadius, (hr0 y).ne']
  have hk := isCompact_closedBall (0 : V) b
  obtain ⟨l, hl, hleq, hmin⟩ := hk.exists_sInf_image_eq_and_le (nonempty_of_mem h0) hc.continuousOn
  obtain ⟨u, hu, hueq, hmax⟩ := hk.exists_sSup_image_eq_and_ge (nonempty_of_mem h0) hc.continuousOn
  rw [packOsc, hleq, hueq] at htd
  have hl0 := hmin 0 h0
  have hu0 := hmax 0 h0
  rw [h0eq] at hl0 hu0
  let α := max (packRadius r y l) (1-t)
  have hα : packRadius r y l ≤ α := le_max_left _ _
  have hα' : 1-t ≤ α := le_max_right _ _
  have h1 : α ≤ 1 := max_le hl0 (by linarith)
  have h2 : α+t ≤ packRadius r y u :=
    le_sub_iff_add_le.mp (max_le (by linarith) (by linarith))
  have iv := isPreconnected_closedBall.intermediate_value hl hu hc.continuousOn
  obtain ⟨v, hv, hv'⟩ := iv (show α ∈ Icc (packRadius r y l) (packRadius r y u) from
    ⟨hα, by linarith⟩)
  obtain ⟨w, hw, hw'⟩ := iv (show α+t ∈ Icc (packRadius r y l) (packRadius r y u) from
    ⟨by linarith, h2⟩)
  rw [mem_closedBall, dist_zero_right] at hv hw
  exact ⟨α, v, w, lt_of_lt_of_le (div_pos (hr0 _) (hr0 _)) hα, h1, by linarith,
    hv, hw, hv', hw'⟩

theorem packClip_fix (has : a ≤ t) (hsa : t ≤ a+e) :
    packClip a e t = t⁻¹ := by rw [packClip, max_eq_left has, min_eq_left hsa]

theorem packClip_lip (ha : 0 < a) (ht : 0 < t) (u v : ℝ) :
    |packClip a t u - packClip a t v| ≤ 1 / a^2 * |u-v| := by
  let x := min (max u a) (a+t)
  let z := min (max v a) (a+t)
  have hx : a ≤ x := le_min (le_max_right _ _) (by linarith)
  have hz : a ≤ z := le_min (le_max_right _ _) (by linarith)
  have hp : a^2 ≤ x*z := by rw [sq]; exact mul_le_mul hx hz ha.le (ha.le.trans hx)
  have hxz : |x-z| ≤ |u-v| := by
    have h' : |x-z| ≤ |max u a - max v a| := by
      have hi := abs_max_sub_max_le_abs (-(max u a)) (-(max v a)) (-(a+t))
      rw [max_neg_neg, max_neg_neg, neg_sub_neg, neg_sub_neg,
        abs_sub_comm (min _ _) _, abs_sub_comm (max _ _) _] at hi
      exact hi
    exact h'.trans (abs_max_sub_max_le_abs _ _ _)
  have hx' := ha.trans_le hx
  have hz' := ha.trans_le hz
  change |x⁻¹-z⁻¹| ≤ _
  rw [show x⁻¹-z⁻¹ = (z-x)/(x*z) by field_simp, abs_div,
      abs_of_pos (mul_pos hx' hz'), abs_sub_comm z x, one_div, inv_mul_eq_div]
  exact div_le_div₀ (abs_nonneg _) hxz (by positivity) hp

theorem packTest_lip (hr : LipschitzWith 1 r) (hy : 0 < r y)
    (ha : 0 < a) (ht : 0 < t) (x z : V) :
    |packTest r y a t x - packTest r y a t z| ≤ 1 / a^2 * dist x z := by
  apply le_trans (packClip_lip ha ht _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold packRadius
  rw [← sub_div, abs_div, abs_of_pos hy, div_le_iff₀ hy, ← Real.dist_eq]
  have hl := hr.dist_le_mul (y + r y • x) (y + r y • z)
  rw [dist_add_left, dist_eq_norm (r y • x), ← smul_sub, norm_smul, Real.norm_of_nonneg hy.le,
    NNReal.coe_one, one_mul, ← dist_eq_norm, mul_comm (r y)] at hl
  exact hl

end Neumann
