module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiOverlapGeometry
public import LiPacking
public import LiMassBudget

@[expose] public section

/-! Polar integration on directions that meet the active part of the cap.
Only a positive margin requires polar data. The clipped radius handles
a singleton and avoids the use of an infinite nearest-neighbour distance. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O

noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {N : ℕ} {μ : Measure (Config N)} {h : R3 → ℝ} {cap decay : ℝ}

open Neumann.YongLi.Overlap

/-- Radius of the clipped cell in units of the local length scale. -/
def radiusRatio (h : R3 → ℝ) (X : Config N) (i : Fin N) :=
  cellRadius h X i / scale h (X i)

/-- Polar data bounding the radial energies on the cap of cosine width `m`. The quarter of the
integrated mean energy majorant must fit within `c`. -/
def PolarCap (f : R3 → ℝ) (β m c : ℝ) : Prop :=
  ∃ (σ : Measure ℝ) (_ : IsProbabilityMeasure σ) (ω : ℝ → ℝ → R3) (F : ℝ → ℝ → ℝ),
    (∀ x n, ‖ω x n‖ = 1) ∧
    (∀ x n, Moments (ω x n)) ∧
    (∀ x ∈ Ioo (1-m) 1, Integrable (F x) σ) ∧
    (∀ x ∈ Ioo (1-m) 1, ∀ n, ∀ R ∈ Icc (β/x) (5/4), Neumann.YongLi.Overlap.tangent (ω x n) f R = 1 →
      (∫ t in (β/x)..R, energy (Neumann.YongLi.Overlap.tangent (ω x n) f) t) ≤ F x n) ∧
    IntervalIntegrable (fun x => ∫ n, F x n ∂σ) volume (1-m) 1 ∧
    1/4 * (∫ x in (1-m)..1, ∫ n, F x n ∂σ) ≤ c

/-- One sixth of the squared residual gradient integrated outside the closed Voronoi cell. -/
def voronoiLoss (h : R3 → ℝ) (X : Config N) (i : Fin N) :=
  (1/6) * (∫ y in {y : R3 | ∀ j, ‖X i-y‖ ≤ ‖X j-y‖}ᶜ,
      ‖siteResidualGradient h (X i) y‖^2 ∂ν)

/-- For sites of positive margin, the scaled Voronoi loss bounds the cap integral. -/
def AngularInput (h : R3 → ℝ) : Prop :=
  ∀ {n : ℕ} (X : Config n), Function.Injective X → ∀ i,
    0 < b h X i - debit h (X i) →
      PolarCap (ratio h (X i)) (radiusRatio h X i)
        (b h X i - debit h (X i)) (scale h (X i) * voronoiLoss h X i)

/-- Bound the fourth power of the positive margin, using cap data only when the margin is
positive. -/
theorem polar_result {f : R3 → ℝ} {β a z d c : ℝ} (D : Site f a z d)
    (hβ : 0 < β) (ha : 0 ≤ a) (hz : 0 ≤ z) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hp : 0 < margin β a z d → PolarCap f β (margin β a z d) c) :
    27/256 * max (margin β a z d) 0 ^ 4 ≤ c := by
  rcases lt_or_ge 0 (margin β a z d) with hm|hm
  · obtain ⟨σ,hσ,ω,F,hu,hM,hI,he,hi,hc'⟩ := hp hm
    exact overlap_of_polar σ D hβ ha hz hd hc ω F hu hM hI he hi (fun _ => hc')
  · rw [max_eq_right hm]
    simpa using hc

/-- The normalized cell radius is positive and its deficit equals the site quantity `b`. -/
theorem clipped_distance (hh : PositiveDensity h cap decay) {X : Config N}
    (hx : Function.Injective X) (i : Fin N) :
    0 < radiusRatio h X i ∧ deficit (radiusRatio h X i) = b h X i := by
  obtain ⟨hr,hu⟩ := (separation hh X hx).1 i
  have hs : 0 < scale h (X i) := inv_pos.mpr (weight_pos hh _)
  have ht := div_pos hr hs
  have h1 := (div_le_one hs).mpr hu
  exact ⟨ht, by rw [deficit,radiusRatio,max_eq_left (sub_nonneg.mpr
    (pow_le_one₀ ht.le h1))]; rfl⟩

end YongLi
