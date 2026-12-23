module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiReduction

@[expose] public section

/-!
# Site estimates and averaging

Express the local packing and overlap inequalities in rescaled coordinates. Sum them
for distinct sites before taking the expectation with respect to the joint law.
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

/-- Local length scale given by the reciprocal cube root of the density. -/
def scale (h : R3 → ℝ) (x : R3) := (weight h x)⁻¹

/-- Density relative to its value at `x`, in coordinates centered at `x` and measured in local
length units. -/
def ratio (h : R3 → ℝ) (x u : R3) := h (x + scale h x • u) / h x

/-- Weighted square of a one-sided deviation of the clipped density ratio, integrated on the
ball of radius `B`. The sign `e` selects the side. -/
def Pdir (e B : ℝ) (h : R3 → ℝ) (x : R3) :=
  ∫ u in ball (0 : R3) B,
    (max (e * (min (ratio h x u) (B^3/‖u‖^3) - 1)) 0)^2 / ‖u‖ ∂ν

/-- Mass above the threshold `(17/10)^3` in the rescaled ball of radius two, capped at `3/4`. -/
def excess (h : R3 → ℝ) (x : R3) :=
  min (3/4) (∫ u in ball (0 : R3) 2, max (ratio h x u - ((17/5)/2)^3) 0 ∂ν)

/-- Contribution of the positive deviation and excess mass, capped at one third. -/
def absorb (h : R3 → ℝ) (x : R3) :=
  min (1/3) (0.366 * Real.sqrt (Pdir 1 (17/5) h x) + 4 * excess h x / 9)

/-- Total correction subtracted from the site deficit in the overlap estimate. -/
def debit (h : R3 → ℝ) (x : R3) := absorb h x + 2*Pdir (-1) (5/2) h x

/-- Weighted site cost including the negative deviation from the packing estimate. -/
def loss (h : R3 → ℝ) (x : R3) :=
  weight h x * (debit h x + 38.3 * Pdir (-1) (5/4) h x)

/-- Half the nearest-neighbour distance clipped at the local scale, with the local scale used
for a singleton. -/
def cellRadius (h : R3 → ℝ) (X : Config N) (i : Fin N) : ℝ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩
    (fun j => if j = i then scale h (X i) else min (scale h (X i)) (‖X i-X j‖/2))

/-- One third of the relative volume missing from the clipped ball compared with the ball of
local radius `scale h (X i)`. -/
def b (h : R3 → ℝ) (X : Config N) (i : Fin N) :=
  (1-(cellRadius h X i / scale h (X i))^3)/3

/-- Integral of the losing density outside the site's winner cell. -/
def L (h : R3 → ℝ) (X : Config N) (i : Fin N) :=
  ∫ y in (winnerCell h X i)ᶜ, losingDensity h X i y ∂ν

/-- Site contributions that dominate the packing terms and sum to at most the integral
of the density to the power `4/3`. -/
def Packing (h : R3 → ℝ) : Prop :=
  ∀ {n : ℕ} (X : Config n), Function.Injective X →
    ∃ C : Fin n → ℝ, (∑ i, C i) ≤ raw.power h ∧
    ∀ i, weight h (X i) * ((1 - 3*b h X i)/0.78 -
      Real.sqrt (3*Pdir (-1) (5/4) h (X i))) ≤ C i

/-- Each scaled site loss dominates the quartic expression in the positive corrected deficit. -/
def Overlap (h : R3 → ℝ) : Prop :=
  ∀ {n : ℕ} (X : Config n), Function.Injective X →
    ∀ i, 27/256 * max (b h X i - debit h (X i)) 0 ^ 4 ≤ scale h (X i) * L h X i

/-- Integrability and upper bound for the site cost averaged against the density. -/
def DensityBudget (h : R3 → ℝ) : Prop :=
  Integrable (fun x => h x * loss h x) ν ∧
  (∫ x, h x * loss h x ∂ν) ≤ 0.008 * raw.power h + 64000 * reserve h

/-- A positive density has positive site weights. -/
theorem weight_pos (hh : PositiveDensity h cap decay) (x : R3) : 0 < weight h x :=
  Real.rpow_pos_of_pos (hh.pos x) _

/-- The integral of each weighted squared deviation is nonnegative. -/
theorem pdir_nn (h : R3 → ℝ) (x : R3) (e B : ℝ) : 0 ≤ Pdir e B h x :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)

/-- The local site charges can be summed before taking any expectation. -/
theorem configuration (hh : PositiveDensity h cap decay) (hp : Packing h) (ho : Overlap h)
    (X : Config N) (hx : Function.Injective X) :
    (11/150 - 0.025 - 0.78^2/(12*38.3)) * (∑ i, weight h (X i)) ≤
    (∑ i, loss h (X i)) + 64000*overlapLoss h X +
      0.78/3*(raw.power h - ∑ i, weight h (X i)) := by
  obtain ⟨C,hC,hc⟩ := hp X hx
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    site (pdir_nn h (X i) (-1) (5/4)) (weight_pos hh (X i)) (ho X hx i) (hc i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  rw [overlapLoss, ite_eq_left hx]
  refine hsum.trans ?_
  unfold L loss
  gcongr

/-- The expected sum of site weights is the integral of the density to the power `4/3`. -/
theorem weight_integral (hn : 0 < N) (hh : PositiveDensity h cap decay) (hs : RawState μ h) :
    Integrates μ (fun X => ∑ i, weight h (X i)) (raw.power h) := by
  have ht := trialDensity_of_rawState hn hh hs
  have hw : (fun x => h x * weight h x) = (fun x => h x ^ (4/3:ℝ)) := by
    funext x
    rw [weight, show (4/3:ℝ) = 1 + 1/3 by norm_num, Real.rpow_add (hh.pos x),
      Real.rpow_one]
  have HI := ht.power_integrable
  rw [← hw] at HI
  have r := (T2.A.l0a.1 hs).2.2.2.2.2.2.2.1 (weight h) HI
  rw [hw] at r
  exact r

/-- Average the configuration estimate and apply the density budget to obtain the refined
decrement from the reserve and mean overlap. -/
theorem averaged (hn : 0 < N) (hh : PositiveDensity h cap decay) (hs : RawState μ h)
    (hp : Packing h) (ho : Overlap h) (hd : DensityBudget h) :
    gain * raw.power h ≤ reserve h + meanOverlap h μ := by
  have hi := (Neumann.Endpoint.screening hn hh hs).1
  have := hs.prob
  obtain ⟨hwi,hw⟩ := weight_integral hn hh hs
  obtain ⟨hli,hl⟩ := (T2.A.l0a.1 hs).2.2.2.2.2.2.2.1 (loss h) hd.1
  have hoi := (T2.B.overlap_of T2.A.trial hn hh hs).2.2.2.2.2.1
  have hpw : ∀ᵐ X ∂μ, Function.Injective X := by
    filter_upwards [hs.ae_all_pair_ne] with X hx
    exact fun i j he => by_contra fun hij => hx i j hij he
  have he := integral_mono_ae
    (hwi.const_mul (11/150 - 0.025 - 0.78^2/(12*38.3)))
    ((hli.add (hoi.const_mul 64000)).add
     (((integrable_const (raw.power h)).sub hwi).const_mul (0.78/3)))
    (hpw.mono (fun X hx => configuration hh hp ho X hx))
  rw [integral_add' (hli.add (hoi.const_mul 64000))
       (((integrable_const (raw.power h)).sub hwi).const_mul (0.78/3)),
     integral_add' hli (hoi.const_mul 64000), integral_const_mul, integral_const_mul,
     integral_const_mul, integral_sub' (integrable_const (raw.power h)) hwi,
     hw,hl,integral_const,probReal_univ,one_smul] at he
  unfold meanOverlap
  have hr := mul_le_mul_of_nonneg_right constants.2.2.le hi.le
  linarith only [he,hr,hd.2]

end YongLi
