module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import GreenClip

@[expose] public section

/-! The boundary cutoff and its divergence.  An integrable pointwise slope
for W also bounds its normal component divided by distance to the boundary. -/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B M t : ℝ} {W : V₃ → V₃} {g : V₃ → ℝ}

lemma off_sphere (c : V₃) (B : ℝ) : ∀ᵐ x, ‖x-c‖ ≠ B := by
  have ha : ∀ᵐ x, x ∉ sphere c B := by
    rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using volume.addHaar_sphere c B
  simpa only [mem_sphere, dist_eq_norm] using ha

lemma cap_deriv_inner (hB : 0 < B) (ht : 0 < t) {x : V₃} (hx : ‖x‖ < B)
    (hs : B^2 - ‖x‖^2 < t) :
    HasFDerivAt (capB B t) ((-(2:ℝ)*t⁻¹) • innerSL ℝ x) x := by
  have hp : 0 < (B^2-‖x‖^2)*t⁻¹ :=
    mul_pos (by nlinarith [norm_nonneg x]) (by positivity)
  have hs' : (B^2-‖x‖^2)*t⁻¹ < 1 := by rwa [← div_eq_mul_inv,div_lt_one ht]
  have hc : Continuous (fun z : V₃ => (B^2-‖z‖^2)*t⁻¹) := by fun_prop
  have he : capB B t =ᶠ[𝓝 x] (fun z => (B^2-‖z‖^2)*t⁻¹) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp),
      hc.continuousAt.eventually (gt_mem_nhds hs')] with z hz hz'
    exact (max_eq_right (le_min zero_le_one (le_of_lt hz))).trans (min_eq_right (le_of_lt hz'))
  refine HasFDerivAt.congr_of_eventuallyEq ?_ he
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_sub (B^2)).mul_const t⁻¹
  convert! hd using 1
  ext y
  simp
  ring

lemma cap_one_near (ht : 0 < t) {x : V₃} (hs : t < B^2-‖x‖^2) :
    capField B t W =ᶠ[𝓝 x] W := by
  have hc : Continuous (fun z : V₃ => B^2-‖z‖^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  have he : 1 ≤ (B^2-‖z‖^2)*t⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ ht,one_mul]; exact le_of_lt hz
  simp [capField,capB,min_eq_left he]

lemma cap_zero_near (hB : 0 < B) (ht : 0 < t) {x : V₃} (hx : B < ‖x‖) :
    capField B t W =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  simp [capField, cap_zero hB ht (show B ≤ ‖y‖ from le_of_lt hy)]

lemma normal_control (hB : 0 < B) {x : V₃} (hx : ‖x‖ < B)
    (HG : 0 ≤ g x) (hc : ∀ y, ‖y‖ ≤ B → ‖W y - W x‖ ≤ g x * ‖y-x‖)
    (hn : ∀ y, ‖y‖ = B → ⟪y,W y⟫_ℝ = 0) :
    |⟪x, W x⟫_ℝ| ≤ (B^2 - ‖x‖^2) * g x := by
  by_cases hx0 : x = 0
  · subst x; simp; positivity
  have hr := norm_pos_iff.mpr hx0
  let y := (B/‖x‖) • x
  have hy : ‖y‖ = B := by
    rw [show y = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have hym : ‖y-x‖ = B-‖x‖ := by
    rw [show y-x = (B/‖x‖-1) • x by simp [y, sub_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_div hr).mpr hx.le))]
    field_simp
  have hxy : ⟪x,W y⟫_ℝ = 0 := by
    have hi := hn y hy
    rw [show y = (B/‖x‖) • x from rfl,real_inner_smul_left] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by positivity)
  have hle := hc y hy.le
  rw [hym, norm_sub_rev] at hle
  calc
    _ = |⟪x,W x - W y⟫_ℝ| := by rw [inner_sub_right, hxy, sub_zero]
    _ ≤ _ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (g x * (B-‖x‖)) := mul_le_mul_of_nonneg_left hle hr.le
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hx.le)) HG]

lemma cap_split_ae (B t : ℝ) :
    ∀ᵐ x : V₃, B^2 - ‖x‖^2 ≠ t := by
  filter_upwards [off_sphere 0 (Real.sqrt (B^2-t))] with x hx h
  apply hx
  rw [sub_zero,show B^2-t = ‖x‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]

lemma cap_diff (hB : 0 < B) (ht : 0 < t) (hw : Controlled B W M g) :
    ∀ᵐ x, DifferentiableAt ℝ (capField B t W) x := by
  filter_upwards [off_sphere 0 B, cap_split_ae B t,
    (ae_restrict_iff' measurableSet_ball).mp hw.diff] with x hx hs hd
  rw [sub_zero] at hx
  rcases lt_or_gt_of_ne hx with h|h
  · specialize hd (mem_ball_zero_iff.mpr h)
    rcases lt_or_gt_of_ne hs with ha|ha
    · exact (cap_deriv_inner hB ht h ha).differentiableAt.smul hd
    · exact hd.congr_of_eventuallyEq (cap_one_near ht ha)
  · exact (differentiableAt_const (0 : V₃)).congr_of_eventuallyEq (cap_zero_near hB ht h)

end Neumann
