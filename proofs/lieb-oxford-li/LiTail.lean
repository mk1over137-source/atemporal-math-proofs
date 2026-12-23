module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiMassCap

@[expose] public section

/-! Reduction to continuum estimates in §§2–3. The integrand H may
be the upper envelope of trials on the retained parameter rectangle.
No finite sums, quadrature constants or numerical guards are inputs. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

open LiMass.Grid

/-- Integrate the field at one site over the full retained parameter rectangle. -/
def tailIntegral (H : R3 → ℝ → ℝ → ℝ) (x : R3) :=
  ∫ θ in (2/B)..1, ∫ α in (9/50:ℝ)..4/7, H x θ α

/-- A field dominating every trial with integrable parameter slices and a global bound on its
excess-weighted moment. -/
structure TailField (h : R3 → ℝ) (k : ℝ) (H : R3 → ℝ → ℝ → ℝ) : Prop where
  trial_le : ∀ x, ∀ θ ∈ Icc (2/B) 1, ∀ α ∈ Icc (9/50:ℝ) (4/7), ∀ l : ℝ,
    0 ≤ l → l ≤ 1 → factor θ α * trial θ α l (positiveAmp h x) ≤ H x θ α
  inner_int : ∀ x, ∀ θ ∈ Icc (2/B) 1, IntervalIntegrable (H x θ) volume (9/50) (4/7)
  outer_int : ∀ x, IntervalIntegrable (fun θ => ∫ α in (9/50:ℝ)..4/7, H x θ α)
    volume (2/B) 1
  spatial_int : Integrable (moment h (fun x => excess h x * tailIntegral H x)) ν
  spatial_le : (∫ x, moment h (fun x => excess h x * tailIntegral H x) x ∂ν) ≤ k

/-- Moment estimates for the two negative oscillations and the positive one with a common
cost. -/
structure Oscillation (h : R3 → ℝ) (j : ℝ) : Prop where
  nn : 0 ≤ j
  small : (∫ x, moment h (Pdir (-1) (5/4) h) x ∂ν) ≤ V (5/4)*j
  large : (∫ x, moment h (Pdir (-1) (5/2) h) x ∂ν) ≤ V (5/2)*j
  positive_int : Integrable (moment h (Pdir 1 (17/5) h)) ν
  positive_le : (∫ x, moment h (Pdir 1 (17/5) h) x ∂ν) ≤ V (17/5)*j

/-- A split of the available reserve between directed oscillation and the excess-weighted
tail. -/
def AnalyticInput (h : R3 → ℝ) : Prop :=
  ∃ j k H, j+k ≤ reserve h ∧ Oscillation h j ∧ TailField h k H

/-- Apply the integral grid bound and the oscillation estimates to obtain the density
estimates. -/
theorem density_of_continuum (ht : TrialDensity h cap decay) (ha : AnalyticInput h) :
    DensityEstimates h := by
  obtain ⟨j,k,H,hr,ho,hf⟩ := ha
  exact density_from_averages ht ho.nn hr ho.small ho.large ho.positive_int ho.positive_le
    (F:=tailIntegral H) (fun x => dominance (Real.sqrt_nonneg _) cap_order
      (hf.trial_le x) (hf.inner_int x) (hf.outer_int x)) hf.spatial_int hf.spatial_le

end YongLi
