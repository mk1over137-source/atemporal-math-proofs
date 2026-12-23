module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import GreenIdentity
public import GreenCompareFinal
public import PackNumericsFinal

@[expose] public section

/-!
Main results in the order of the manuscript. The weak identity and the exact
self-energy have been discharged before entering this file.
-/
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace NNReal
noncomputable section
namespace Neumann
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "δ" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {b B L h e t₀ : ℝ} {v w z : V₃} {f r : V₃ → ℝ}

theorem two_point (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    (f v - f w)^3 ≤ (8*L + 3/4 * offset B b * (f v - f w)) * dirichlet B f :=
  two_point_of_green real_green hb hbB hv hw hL hl hD hs

theorem best_affine (hb : 0 < b) (hbB : b < B) :
    AffineAdmissible b B 8 (3/4 * offset B b) ∧
    ∀ A K, AffineAdmissible b B A K → 8 ≤ A ∧ (A = 8 → 3/4 * offset B b ≤ K) :=
  sharp_affine_of_green real_green hb hbB

theorem oscillation (hb : 0 < b) (hbB : b < B)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y) :
    let D := sSup (f '' closedBall 0 b) - sInf (f '' closedBall 0 b)
    0 < D → D < 4*L*(B-b) →
      D^3 ≤ (8*L + 3/4 * offset B b * D) * dirichlet B f :=
  oscillation_of_green real_green hb hbB hL hl

theorem dipole_maximum (hh : 0 < h) (hhb : h ≤ b) (hB : b+h < B)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hz : ‖z‖ = b) (hd : 2*h ≤ dist v w) :
    dirichlet B (dipole B h v w)/3 = 8/(3*h) - 2/dist v w + regularPair B v w ∧
    dirichlet B (dipole B h v w) ≤ dirichlet B (dipole B h z (-z)) ∧
    dirichlet B (dipole B h z (-z))/3 = 8/(3*h) + offset B b :=
  antipodal_of_green real_green hh hhb hB hv hw hz hd

theorem optimized (hb : 0 < b) (hbB : b < B) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hL : 0 < L) (hl : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → |f x - f y| ≤ L * dist x y)
    (hD : 0 < f v - f w) (hs : f v - f w < 4*L*(B-b)) :
    let z := optScale L (offset B b) (f v - f w)
    (f v - f w)^3 ≤ 16*L/(z^2 * (3-z)) * dirichlet B f ∧
    (offset B b ≠ 0 → 16*L/(z^2 * (3-z)) < 8*L + 3/4 * offset B b * (f v - f w)) :=
  optimized_of_green real_green hb hbB hv hw hL hl hD hs

theorem packing (hb : 0 < b) (hk : 0 ≤ offset B b)
    (ht₀ : 0 < t₀) (hte : t₀ < e) (he : e < 1) (hB : e/4 < B-b)
    (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    (∫ y, ((1-t₀)^3 - packWeight e (relativeOsc r b y)) * ((r y)⁻¹)^4 ∂packVolume) ≤
      packF b B t₀ e * ∫ z, ‖gradient (fun u => (r u)⁻¹) z‖^2 ∂packVolume :=
  packing_of_green real_green hb hk ht₀ hte he hB hr hr0 hi

theorem packing_numeric (hr : LipschitzWith 1 r) (hr0 : ∀ z, 0 < r z)
    (hi : Integrable (fun z => ((r z)⁻¹)^4 + ‖gradient (fun u => (r u)⁻¹) z‖^2) packVolume) :
    (∫ y, ((1-0.013)^3 - packWeight 0.08 (relativeOsc r 2.415 y)) * ((r y)⁻¹)^4 ∂packVolume) ≤
      518000 * ∫ z, ‖gradient (fun u => (r u)⁻¹) z‖^2 ∂packVolume := by
  exact (packing (by norm_num : (0:ℝ)<2.415)
    (by linarith only [Example.new_interval.1] : 0 ≤ offset 2.51 2.415)
    (by norm_num : (0:ℝ)<0.013) (by norm_num : (0.013:ℝ)<0.08) (by norm_num)
    (by norm_num) hr hr0 hi).trans
      (mul_le_mul_of_nonneg_right Example.factor_upper.le (integral_nonneg fun _ => sq_nonneg _))
end Neumann
