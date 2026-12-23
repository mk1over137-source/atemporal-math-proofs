module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatBalanceDensity
public import HeatForcePair

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "μ₂" => Measure.prod (volume : Measure V) (volume : Measure V)
variable {B m h a r t s : ℝ} {e x y : V} {u v : V → ℝ}

private theorem pos_tangent (x y : ℝ) :
    2*max 0 x*(y-x) ≤ (max 0 y)^2 - (max 0 x)^2 := by
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (max 0 y)]
  rw [max_eq_right hx]
  nlinarith only [sq_nonneg (max 0 y-x),mul_le_mul_of_nonneg_left (le_max_right 0 y) hx]

private theorem clamp_identity {l q b z : ℝ} (hl : l ≤ b) (ha : 0 ≤ a)
    (hu : (q + a * min b (max l q)) / (1 + a) = z) :
    q - z = a * (max 0 (z-b) - max 0 (l-z)) := by
  have h := (div_eq_iff (by positivity : (1:ℝ)+a ≠ 0)).mp hu
  rcases le_or_gt q l with hq|hq
  · rw [max_eq_left hq,min_eq_right hl] at h
    have hz : z ≤ l := le_of_mul_le_mul_right
      (show z*(1+a) ≤ l*(1+a) by linarith only [h,hq]) (by positivity)
    rw [max_eq_left (sub_nonpos.mpr (hz.trans hl)),max_eq_right (sub_nonneg.mpr hz)]
    linarith
  rw [max_eq_right hq.le] at h
  rcases le_or_gt q b with hb|hb
  · rw [min_eq_right hb] at h
    have hz : z = q := mul_right_cancel₀ (show 1+a ≠ 0 by positivity) (by linarith only [h])
    rw [hz,max_eq_left (sub_nonpos.mpr hb),max_eq_left (sub_nonpos.mpr hq.le)]
    ring
  rw [min_eq_left hb.le] at h
  have hz : b ≤ z := le_of_mul_le_mul_right (show b*(1+a) ≤ z*(1+a) by linarith only [h,hb])
    (by positivity)
  rw [max_eq_right (sub_nonneg.mpr hz),max_eq_left (sub_nonpos.mpr (hl.trans hz))]
  linarith

/-- Gaussian average of `u` evaluated at the drifted point. -/
def heatEval (B m h : ℝ) (u : V → ℝ) (x : V) :=
  heatAverage h u (heatDrift B (m*h) x)

theorem heat_tangent (ha : 0 ≤ a) (he : ‖e‖ = 1) (hst : s ≤ r + t)
    (hu : heatStep B (m * h) h a r t s e u = u) (v : V → ℝ) (x : V) :
    2*(heatEval B m h u x-u x)*(v x-u x) ≤
      a*(heatObstacle s r t e x (v x) - heatObstacle s r t e x (u x)) := by
  have hd : s-‖x-r • e‖ ≤ ‖x+t • e‖ := by
    have h1 := norm_sub_le (x+t • e) (x-r • e)
    rw [show x+t • e - (x-r • e) = (r+t) • e by module,
      norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    linarith only [h1,le_abs_self (r+t),hst]
  have hi : (heatEval B m h u x + a * min ‖x+t • e‖
      (max (s-‖x-r • e‖) (heatEval B m h u x)))/(1+a) = u x := by
    simpa only [heatStep,heatBlend,Function.comp_apply,heatClamp,neg_smul,
      sub_neg_eq_add,heatEval] using congrFun hu x
  rw [clamp_identity hd ha hi]
  unfold heatObstacle
  linarith only [mul_le_mul_of_nonneg_left
    (pos_tangent (s-‖x-r • e‖-u x) (s-‖x-r • e‖-v x)) ha,
    mul_le_mul_of_nonneg_left (pos_tangent (u x-‖x+t • e‖) (v x-‖x+t • e‖)) ha]

/-- Twice the time step times the nonlocal energy. -/
def heatIntegrand (B m h a r t s : ℝ) (e : V) (u : V → ℝ) (z : V × V) :=
  heatPair B m h z.1 z.2 *
    ((u z.1-u z.2)^2 + 2*a*heatObstacle s r t e z.1 (u z.1))

/-- Correction term whose integral over the second point vanishes. -/
def heatRow (B m h : ℝ) (u v : V → ℝ) (z : V × V) :=
  heatPair B m h z.1 z.2 * (heatEval B m h u z.1-u z.2) * (v z.1-u z.1)

/-- Difference of the cost densities for `u` and `v` plus four times the row correction. -/
def heatGap (B m h a r t s : ℝ) (e : V) (u v : V → ℝ) (z : V × V) :=
  heatIntegrand B m h a r t s e u z - heatIntegrand B m h a r t s e v z +
    4*heatRow B m h u v z

private theorem heat_gap_one (ha : 0 ≤ a) (he : ‖e‖ = 1) (hst : s ≤ r + t)
    (hu : heatStep B (m * h) h a r t s e u = u) (hh : 0 < h) (v : V → ℝ) (x y : V) :
    heatGap B m h a r t s e u v (x,y) ≤
      2*heatPair B m h x y*(u x-u y)*((v x-u x)+(v y-u y)) := by
  have hp := (heatPair_pos hh B m x y).le
  have h1 := mul_le_mul_of_nonneg_left (heat_tangent ha he hst hu v x) hp
  have h2 := mul_nonneg hp (sq_nonneg (v x-v y-(u x-u y)))
  simp only [heatGap,heatIntegrand,heatRow]
  linarith only [h1,h2]

/-- Absolute difference of the two weighted transition densities times the distance. -/
def heatDefect (B m h : ℝ) (z : V × V) :=
  |heatPair B m h z.1 z.2 - heatPair B m h z.2 z.1| * ‖z.1-z.2‖

theorem heat_gap_pair (ha : 0 ≤ a) (he : ‖e‖ = 1) (hst : s ≤ r + t)
    (hu : heatStep B (m * h) h a r t s e u = u) (hh : 0 < h)
    (hu' : HeatTrial r t s e u) (hv : ∀ x, v x ∈ Icc 0 s) (z : V × V) :
    heatGap B m h a r t s e u v z + heatGap B m h a r t s e u v z.swap ≤
      4*s*heatDefect B m h z := by
  obtain ⟨x,y⟩ := z
  have hi : |u x-u y| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul,dist_eq_norm] using hu'.lip.dist_le_mul x y
  have hj : |(v x-u x)+(v y-u y)| ≤ 2*s := by
    rw [abs_le]
    constructor <;> linarith [(hv x).1,(hv x).2,(hv y).1,(hv y).2,
      (hu'.bounds x).1,(hu'.bounds x).2,(hu'.bounds y).1,(hu'.bounds y).2]
  refine (add_le_add (heat_gap_one ha he hst hu hh v x y)
    (heat_gap_one ha he hst hu hh v y x)).trans ?_
  let p := heatPair B m h x y - heatPair B m h y x
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hi (abs_nonneg p)) hj
    (abs_nonneg _) (mul_nonneg (abs_nonneg p) (norm_nonneg _))
  rw [← abs_mul,← abs_mul] at h
  simp only [heatDefect]
  unfold p at h
  linarith only [(le_abs_self _).trans h]

end Neumann
