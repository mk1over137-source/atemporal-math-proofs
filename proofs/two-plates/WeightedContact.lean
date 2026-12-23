-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDensity
public import WeightedCap

@[expose] public section

/-! # Propagation of contact in a reflected obstacle problem -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] {S : Shells ι} {K : ℝ≥0} {u : Space n → ℝ}
  {c p q : Space n} {B s : ℝ} {P : Profiles}

variable (hm : Minimizes P (S.domain B n) p q u (fderiv ℝ u)) (hu : LipschitzWith K u)
include hm hu

/-- Upward variations are available when the upper obstacle has positive slack. -/
theorem Minimizes.low_contact (hc : ‖c‖ < B) (hn : ∀ x, 0 ≤ u x)
    (h : 0 < P.U ‖c - q‖) (he : u c = 0) : ∀ᶠ x in 𝓝 c, u x = 0 :=
  S.local_zero hu hc he (Eventually.of_forall hn) (hm.radial_upper hu (he.trans_lt h))

/-- Upper range endpoint with room below for a downward variation. -/
theorem Minimizes.high_contact (hc : ‖c‖ < B) (hn : ∀ x, u x ≤ s)
    (h : P.L ‖c - p‖ < s) (he : u c = s) : ∀ᶠ x in 𝓝 c, u x = s := by
  have hl : LipschitzWith K (fun x => s - u x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact hu.dist_le_mul x y
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, radialMoment (S.domain B n) (fun x => s - u x) c r ≤ 0 := by
    filter_upwards [hm.radial_lower hu (h.trans_eq he.symm)] with r hr
    rw [radial_const_sub]
    exact neg_nonpos.mpr hr
  have hz := S.local_zero hl hc (sub_eq_zero.mpr he.symm)
    (Eventually.of_forall fun x => sub_nonneg.mpr (hn x)) hh
  exact hz.mono fun _ hx => (sub_eq_zero.mp hx).symm

/-- If two ordered values coincide, a positive test at the first center
and a negative test at its image give a minimum principle for the difference. -/
theorem Minimizes.mirror_contact (R : Space n ≃ₗᵢ[ℝ] Space n) (hc : ‖c‖ < B)
    (hn : ∀ᶠ x in 𝓝 c, u (R x) ≤ u x)
    (hU : u c < P.U ‖c - q‖) (hL : P.L ‖R c - p‖ < u (R c))
    (he : u c = u (R c)) : ∀ᶠ x in 𝓝 c, u x = u (R x) := by
  have hv := hu.comp R.lipschitzWith
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, radialMoment (S.domain B n) (u - u ∘ R) c r ≤ 0 := by
    filter_upwards [hm.radial_lower hu hL, hm.radial_upper hu hU] with r hl hr
    rw [radial_sub _ hu hv, radial_isometry]
    exact sub_nonpos.mpr (hr.trans hl)
  have hz := S.local_zero (hu.sub hv) hc (sub_eq_zero.mpr he)
    (hn.mono fun _ hx => sub_nonneg.mpr hx) hh
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

end Weighted
