module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import Screening
public import ChargeBridge
public import SiteRadii
public import TransportBounds
public import PairBounds
public import Physical

@[expose] public section

/-!
# The Neumann estimate in physical units

The transport lower bound and the overlap upper bound use the same observed mass.
Screening supplies the smooth estimate. Closure extends it to probability laws
whose summed spatial marginals have a density.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
open LiebOxford.Blueprint.T2O

noncomputable section
namespace Neumann.Endpoint
local notation "ν₀" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

open Neumann.Endpoint.Transport

/-- Expected normalized packing integral, with the same site radii in both inequalities. -/
def observedMass (r : R3 → ℝ) (μ : Measure (Config N)) : ℝ :=
  (∫ y, ((r y)⁻¹)^4 * (∫ X, ∑ i, Ω (small r) y (X i) ∂μ) ∂packVolume)/(κ*u)

/-- Transfer the site weight from the spatial marginal to the expected sum over sites. -/
theorem observed_test (hh : PositiveDensity h cap decay) (hs : RawState μ h)
    (S : R3 → ℝ) (hsm : Measurable S) (y : R3) :
    (∫ x, Ω S y x ∂spatialLaw h) = ∫ X, ∑ i, Ω S y (X i) ∂μ := by
  have hm : Measurable (Ω S y) := by
    unfold Ω
    exact Measurable.ite (measurableSet_lt measurable_const hsm) (by fun_prop) measurable_const
  exact spatialLaw_test hh hs hm (fun x => (Ω_bounds S y x).1) (fun x => (Ω_bounds S y x).2)

/-- Bound the same observed mass by transport from below and overlap from above. -/
theorem transport_and_overlap (hN : 0 < N) (hh : PositiveDensity h cap decay)
    (hs : RawState μ h) :
    let r := raw.r h u
    weightedMass r - Endpoint.T*Real.sqrt (mass4 r * radiusEnergy r) ≤ observedMass r μ ∧
    observedMass r μ ≤ mass4 r/(k0*u)+pair*meanOverlap h μ := by
  let r := raw.r h u
  have ht := trialDensity_of_rawState hN hh hs
  have hm := ht.mass_ge_one
  have hr : LipschitzWith 1 r := charge_radius_lipschitz hh hm
  have hp : ∀ y, 0 < r y := charge_radius_pos hh hm
  have hi := charge_integrable hh hm
  have hsm := small_measurable hr.continuous hp
  have hc := small_comparison hr.continuous hp
  have := hs.prob
  have : IsFiniteMeasure (spatialLaw h) := spatialLaw_finite hs
  constructor
  · have hu : ∀ v, (spatialLaw h).real (ball v (r v)) = u := charge_ball_mass hh hm
    have hl := transport_lower hr hp hi hu hsm (both_radii hr.continuous hp)
      hc (large_comparison hr.continuous hp)
    simp_rw [observed_test hh hs (small r) hsm] at hl
    exact hl
  · have hq : Integrable (fun y => ((r y)⁻¹)^4) packVolume := by
      have := hr.continuous
      refine hi.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((r y)⁻¹)^4)]
      exact le_add_of_nonneg_right (by positivity)
    have hlo := (T2.B.overlap_of T2.A.trial hN hh hs).2.2.2.2.2.1
    exact Pair.law_upper hsm hr.continuous hp hq hc hlo
      (ae_of_all _ (overlap_nonneg hN ht)) (occupancy_at_u hN hh hs)

/-- Full gain for positive smooth raw marginals, before the physical change of units. -/
theorem smooth_gain : SmoothRawNBodyBound (9/10 - delta revisedFactor) := by
  intro n f m hn _ hreg hs
  obtain ⟨c,d,hh⟩ := hreg
  obtain ⟨hI,hJ,hL,hD⟩ := screening hn hh hs
  have hm := (trialDensity_of_rawState hn hh hs).mass_ge_one
  obtain ⟨hA,hE⟩ := charge_bounds hh hm
  obtain ⟨hlo,hhi⟩ := transport_and_overlap hn hh hs
  have h := (radius_endpoint (charge_radius_lipschitz hh hm) (charge_radius_pos hh hm)
    (charge_integrable hh hm) hI hJ hL hD hA hE hlo hhi).1
  unfold endpoint at h
  have h' := (div_le_iff₀ hI).mp (le_of_mul_le_mul_right h conversion_pos)
  change _ ≤ pairEnergy m - raw.energy f
  linarith only [h']

/-- The exact improved coefficient in physical units. -/
theorem global_endpoint : LiebOxfordUpperBound (endpoint revisedFactor) :=
  physical_endpoint smooth_gain

/-- The Neumann upper bound rounded up to a rational decimal in physical units. -/
theorem global_decimal : LiebOxfordUpperBound 1.450792758613765506 :=
  physical_decimal smooth_gain

/-- Strict decimal bound on the infimum of admissible coefficients. -/
theorem global_infimum :
    sInf {k : ℝ | 0 ≤ k ∧ LiebOxfordUpperBound k} < 1.450792758613765506 :=
  physical_infimum smooth_gain

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- No assumptions about screening, smoothness, packing or finite Coulomb energy.
The pair kernel takes the value infinity at a collision. -/
theorem lieb_oxford {n : ℕ} (law : Measure (Fin n → V)) [IsProbabilityMeasure law]
    (ρ : V → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin n, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : V × V, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin n → V, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal 1.450792758613765506 * ∫⁻ x : V, ENNReal.ofReal (ρ x ^ (4/3:ℝ)) :=
  classical_decimal smooth_gain law ρ hρ h1 hm

end Neumann.Endpoint
