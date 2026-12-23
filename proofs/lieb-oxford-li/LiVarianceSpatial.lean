module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import LiVarianceScalar
public import LO_C0_Final

@[expose] public section

/-!
# Pointwise comparison of two charge gradients

The expansion writes each local moment as the fourth power of the reciprocal radius
times a scalar factor. Monotonicity in the charge lets us apply the scalar comparison
to a pair of points on the charge curve at the same spatial location.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Third-order regularity and derivative identities from Pálsson’s screening theory. -/
theorem smoothThird : L11aStatement :=
  Y.l11a_of X.l3 X.l3b X.l4 X.l4Substitution X.l5 X.l6

/-- Spatial integrand for the lower bound on the first moment `U`. -/
def localU (h : R3 → ℝ) (s : ℝ) (y : R3) : ℝ :=
  (raw.q h s y)^4 - 2/s*(raw.q h s y*raw.S h s y) + 1/s^2*raw.hKernel h s y

/-- Spatial integrand for the lower bound on the moment `E`. -/
def localE (h : R3 → ℝ) (s : ℝ) (y : R3) : ℝ :=
  s*thirdKernel h s y - 3/s*(raw.q h s y*raw.S h s y) + 2/s^2*raw.hKernel h s y

/-- The charge times the cube of the inverse radius divided by the spherical mean. -/
def sx (h : R3 → ℝ) (s : ℝ) (y : R3) :=
  s*(raw.q h s y)^3/sphereMean h y (raw.r h s y)

/-- Positivity and gradient bounds for a charge strictly between zero and the total mass. -/
theorem profile (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) (y : R3) :
    0 < raw.q h s y ∧ 0 < sx h s y ∧ ‖∇ (raw.r h s) y‖ < 1 ∧
    ‖∇ (raw.q h s) y‖ = (raw.q h s y)^2*‖∇ (raw.r h s) y‖ := by
  have hb := (X.l4 hh).2.2.1 s hs y
  have hr : 0 < raw.r h s y := hb.2.2.2.1
  have hq : raw.q h s = fun u => (raw.r h s u)⁻¹ := by
    ext u
    exact ite_eq_left hs
  have hqy : 0 < raw.q h s y := by rw [hq]; exact inv_pos.mpr hr
  have hp : 0 < sx h s y :=
    div_pos (mul_pos hs.1 (pow_pos hqy _)) (((smoothThird hh).2.1 s hs).1 y)
  refine ⟨hqy,hp,hb.2.2.2.2.2.2.2.2.2.1,?_⟩
  have hd := hb.2.2.2.2.2.2.2.1
  have hcomp := (hasDerivAt_inv hr.ne').comp_hasFDerivAt y hd.hasFDerivAt
  have hgrad : HasGradientAt (raw.q h s) (-((raw.r h s y)^2)⁻¹ • ∇ (raw.r h s) y) y := by
    rw [hq, hd.gradient]
    apply hcomp.congr_fderiv
    ext v
    simp
  rw [hgrad.gradient, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    hq, inv_pow]

/-- Factor each local integrand into a scaling term and its scalar factor. -/
theorem expansion (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) (y : R3) :
    localU h s y = (raw.q h s y)^4*d ‖∇ (raw.r h s) y‖ (sx h s y) ∧
    localE h s y = (raw.q h s y)^4*e ‖∇ (raw.r h s) y‖ (sx h s y) := by
  have hr : 0 < raw.r h s y := ((X.l4 hh).2.2.1 s hs y).2.2.2.1
  have hb := ((smoothThird hh).2.1 s hs).1 y
  have hx := (profile hh hs y).2.1
  have hp := hs.1
  rw [d_expand hx, e_expand hx]
  simp only [localU, localE, sx, thirdKernel, Units.hKernel, Units.S, Units.q,
    ite_eq_right hp.ne', ite_eq_left hs, Units.sigma]
  constructor <;> field_simp

/-- The first integrand dominates the squared gradient. The second is nonnegative. -/
theorem local_bounds (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) (y : R3) :
    ‖∇ (raw.q h s) y‖^2 ≤ localU h s y ∧ 0 ≤ localE h s y := by
  obtain ⟨_,hp,hb,hg⟩ := profile hh hs y
  have hn : 0 ≤ 1-‖∇ (raw.r h s) y‖^2 := by nlinarith [norm_nonneg (∇ (raw.r h s) y)]
  rw [(expansion hh hs y).1, (expansion hh hs y).2, hg, mul_pow, ← pow_mul]
  unfold d e
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  · positivity

/-- Apply the scalar estimate to the gradients at two ordered charges at the same point. -/
theorem local_cross (hh : PositiveDensity h cap decay)
    (hs : s ∈ Ioo 0 (raw.mass h)) (ht : t ∈ Ioo 0 (raw.mass h)) (hst : s ≤ t) (y : R3) :
    inner ℝ (∇ (raw.q h s) y) (∇ (raw.q h t) y) ≤
      (1-29/100)*localU h s y + (29/100)*localU h t y + (4/25)*localE h s y := by
  obtain ⟨hqs,hx,hb,hg⟩ := profile hh hs y
  obtain ⟨hqt,_,hb',hg'⟩ := profile hh ht y
  have hsm := ((X.l4 hh).1 y).1
  have h1 := (X.l4 hh).2.2.1 s hs y
  have h2 := (X.l4 hh).2.2.1 t ht y
  have hq : raw.q h t y ≤ raw.q h s y := by
    rw [Units.q, Units.q, ite_eq_left hs, ite_eq_left ht]
    apply inv_anti₀ h1.2.2.2.1
    apply (hsm.le_iff_le (mem_Ioi.mpr h1.2.2.2.1) (mem_Ioi.mpr h2.2.2.2.1)).mp
    rw [h1.2.2.2.2.1,h2.2.2.2.2.1]
    exact hst
  have hh1 : ‖∇ (raw.q h t) y‖ / (raw.q h s y)^2 ≤ 1 := by
    rw [div_le_one (by positivity), hg']
    exact (mul_le_of_le_one_right (sq_nonneg _) hb'.le).trans (pow_le_pow_left₀ hqt.le hq _)
  have hscl := scalar (norm_nonneg _) hb.le hh1 hx
  have hscl' := mul_le_mul_of_nonneg_left hscl (pow_nonneg hqs.le 4)
  refine (real_inner_le_norm _ _).trans ?_
  rw [hg, (expansion hh hs y).1, (expansion hh hs y).2]
  refine le_trans ?_ (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (local_bounds hh ht y).1 (by norm_num : (0:ℝ) ≤ 29/100)) _) _)
  field_simp at hscl'
  linarith only [hscl']

end LiVariance
