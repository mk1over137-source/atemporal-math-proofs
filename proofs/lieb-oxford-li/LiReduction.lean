module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import GlobalBound

@[expose] public section

/-! Use Pálsson's full overlap (including its nonnegative background term).
Linearize the fourth and second powers at each site before summing.
This avoids measurability requirements on the selected nearest neighbour.
The larger tangent coefficient 38.3 uses the exact value of η.
-/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

/-- Exact normalization constant in Li's oscillation estimate. -/
def eta : ℝ := (7*(4/7)^3 - 3*(4/7)^7)/4

/-- Factor multiplying the variance deficit for a ball of radius `B`. -/
def V (B : ℝ) := 105*B^4 / (4*eta)

/-- Refined decrement from the normalized ion-sphere coefficient `9/10`. -/
def gain : ℝ := 0.0000006095

/-- Decrement of `6/10^7` in Li's stated bound. -/
def quoted : ℝ := 0.0000006

/-- Physical coefficient corresponding to a normalized decrement `d`. -/
def coeff (d : ℝ) := (9/10 - d) * Neumann.Endpoint.conversion

/-- Part of the screening deficit left after subtracting the variance correction. -/
def reserve (h : R3 → ℝ) :=
  oEulerDeficit h - 3/8 * variance (raw.Z h)

/-- Exact arithmetic for the oscillation coefficients and the remaining slack at the refined
decrement. -/
theorem constants :
    eta = 256624/823543 ∧
    4.4 * V (17/5) + 2 * V (5/2) + 38.3 * V (5/4) < 64000 ∧
    0.008 + 0.025 + 0.78^2/(12*38.3) + 64000*gain < 11/150 := by
  norm_num [eta,V,gain]

/-- Strict decimal upper bounds and ordering of the two physical coefficients. -/
theorem decimals :
    coeff gain < 1.450791776106 ∧ coeff quoted < 1.450791791420 ∧
    coeff gain < coeff quoted ∧ 0 < coeff gain := by
  have hp := Neumann.Endpoint.conversion_pos
  unfold coeff gain quoted
  refine ⟨?_,?_,by linarith,by positivity⟩
  all_goals
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [mul_pow, Neumann.Endpoint.conversion_cube]
    linarith only [Real.pi_lt_d20]

/-- No variance assumption. This is (2) with the full mean overlap. -/
theorem screen (hn : 0 < N) (hh : PositiveDensity h cap decay) (hs : RawState μ h) :
    raw.energy h - pairEnergy μ ≤
      9/10 * raw.power h - reserve h - meanOverlap h μ := by
  have hov := T2.B.overlap_of T2.A.trial hn hh hs
  have ht := (T2.A.trial (trialDensity_of_rawState hn hh hs)).1
  unfold reserve oEulerDeficit
  linarith only [hov.1,hov.2.1,ht]

/-- Only the product of the two cost factors enters the quartic tangent. -/
theorem quarter {b d s L : ℝ}
    (hl : 27 / 256 * max (b - d) 0 ^ 4 ≤ s * L) :
    b ≤ d + 0.025 + 64000 * s * L := by
  let x := max (b-d) 0
  have hp : 0 ≤ (30*x - 1)^2 * ((30*x+1)^2 + 2) := by positivity
  have h : b - d ≤ x := le_max_left _ _
  change 27/256 * x^4 ≤ s*L at hl
  linarith only [hp,hl,h]

/-- Bound the square-root term by its affine tangent of slope `38.3`. -/
theorem half {p : ℝ} (hp : 0 ≤ p) :
    (0.78/3) * Real.sqrt (3*p) ≤ 38.3*p + 0.78^2/(12*38.3) := by
  have h := sq_nonneg (38.3 * Real.sqrt (3*p) - 0.78/2)
  linarith only [h,Real.sq_sqrt (show 0 ≤ 3*p by positivity)]

/-- Cube root of the density at a site, the reciprocal of its local length scale for positive
densities. -/
def weight (h : R3 → ℝ) (x : R3) := h x ^ (1/3:ℝ)

/-- Combine the overlap and packing bounds at one site using the quartic and square-root
tangents. -/
theorem site {p d b w L c : ℝ} (hp : 0 ≤ p) (hw : 0 < w)
    (hl : 27 / 256 * max (b - d) 0 ^ 4 ≤ w⁻¹ * L)
    (hc : w * ((1 - 3 * b) / 0.78 - Real.sqrt (3 * p)) ≤ c) :
    (11/150 - 0.025 - 0.78^2/(12*38.3)) * w ≤
      w * (d + 38.3*p) + 64000*L + (0.78/3)*(c-w) := by
  have h₁ := mul_le_mul_of_nonneg_left (quarter hl) hw.le
  have h₂ := mul_le_mul_of_nonneg_left (half hp) hw.le
  rw [mul_add, ← mul_assoc w _ L, mul_left_comm w (64000:ℝ), mul_inv_cancel₀ hw.ne', mul_one] at h₁
  generalize Real.sqrt (3*p) = y at *
  norm_num at hc h₁ h₂ ⊢
  linarith only [hc,h₁,h₂]

/-- §6, before the variance estimate, without averaging or square roots.
The symbols j and k are the two *unnormalized* Jensen deficits. -/
theorem budget {I j k p d : ℝ} (hj : 0 ≤ j)
    (hp : p ≤ V (5 / 4) * j)
    (hd : d ≤ 0.008 * I + (4.4 * V (17 / 5) + 2 * V (5 / 2)) * j + 64000 * k) :
    d + 38.3*p ≤ 0.008*I + 64000*(j+k) := by
  linarith only [hp,hd,mul_le_mul_of_nonneg_right constants.2.1.le hj]

end YongLi
