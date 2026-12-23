module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3 (CC BY 4.0). Proofs assisted by OpenAI Codex.
public import LiMultiplierSymmetry
public import LiMultiplierDirected
public import LiTail

@[expose] public section

/-! The two directed estimates in Li §3 follow from the full
translation-difference bounds. Polar coordinates, sign symmetry and
the integrability of all three moments are included. -/
open Set Metric MeasureTheory
open scoped ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
local notation "S" => Metric.sphere (0:R3) 1
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- The squared increment splits pointwise into its positive and negative contributions. -/
theorem dir_split (h : R3 → ℝ) (B t : ℝ) (x : R3) (ω : S) :
    ENNReal.ofReal ((flat h t (x + (B*t) • ω.val) - flat h t x)^2 / t^5) =
      ENNReal.ofReal (dirCore 1 B h t x ω) + ENNReal.ofReal (dirCore (-1) B h t x ω) := by
  unfold dirCore
  generalize flat h t (x + (B*t) • ω.val) - flat h t x = v
  rcases le_total 0 v with hv|hv
  · simp [max_eq_left hv,max_eq_right (neg_nonpos.mpr hv)]
  · simp [max_eq_right hv,max_eq_left (neg_nonneg.mpr hv)]

/-- Integrate the sign decomposition over all positive scales. -/
theorem full_split (hh : PositiveDensity h cap decay) (B : ℝ) :
    fullEnergy B h = dirEnergy 1 B h + dirEnergy (-1) B h := by
  have : SFinite ν := by unfold Units.space; infer_instance
  have hm := hh.smooth.continuous.measurable
  have hw (t : ℝ) (x : R3) : Measurable (fun ω : S =>
      ENNReal.ofReal (dirCore 1 B h t x ω)) := by unfold dirCore flat; fun_prop
  have hx (t : ℝ) : Measurable (fun x : R3 => ∫⁻ ω : S,
      ENNReal.ofReal (dirCore 1 B h t x ω) ∂unitSphereMeasure) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry dirCore flat
    fun_prop
  have ht : Measurable (fun t : ℝ => ∫⁻ x, ∫⁻ ω : S,
      ENNReal.ofReal (dirCore 1 B h t x ω) ∂unitSphereMeasure ∂ν) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry dirCore flat
    fun_prop
  rw [fullEnergy,dirEnergy,dirEnergy,← lintegral_add_left ht]
  apply lintegral_congr
  intro t
  rw [← lintegral_add_left (hx t)]
  apply lintegral_congr
  intro x
  rw [← lintegral_add_left (hw t x)]
  exact lintegral_congr (dir_split h B t x)

/-- Sign symmetry makes the full energy twice either directed energy. -/
theorem full_twice (hh : PositiveDensity h cap decay) (B : ℝ) {e : ℝ}
    (hs : e = 1 ∨ e = -1) :
    fullEnergy B h = 2 * dirEnergy e B h := by
  rw [full_split hh B,two_mul]
  rcases hs with rfl|rfl
  · rw [dir_symm hh 1 B]
  · rw [dir_symm hh 1 B]

/-- A full energy estimate supplies integrability and the moment estimate for either sign. -/
theorem directed_of_full (hh : PositiveDensity h cap decay) {e B j : ℝ} (hB : 0 < B)
    (hj : 0 ≤ j) (hs : e = 1 ∨ e = -1)
    (he : fullEnergy B h ≤ ENNReal.ofReal (35/(2*eta)*B^2*j)) :
    Integrable (moment h (Pdir e B h)) ν ∧
    (∫ x, moment h (Pdir e B h) x ∂ν) ≤ V B * j := by
  apply directed_bound hh hB hj
  rw [full_twice hh B hs, show 35/(2*eta)*B^2*j = 2*(35/(4*eta)*B^2*j) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at he
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)).mp he

/-- Apply the uniform energy estimate at the three radii used by the density argument. -/
theorem oscillation_of_full (hh : PositiveDensity h cap decay) {j : ℝ} (hj : 0 ≤ j)
    (he : ∀ B : ℝ, 5/4 ≤ B → fullEnergy B h ≤ ENNReal.ofReal (35/(2*eta)*B^2*j)) :
    Oscillation h j := by
  have ha := directed_of_full (e:=-1) hh (by norm_num : (0:ℝ)<5/4) hj (Or.inr rfl)
    (he (5/4) le_rfl)
  have hb := directed_of_full (e:=-1) hh (by norm_num : (0:ℝ)<5/2) hj (Or.inr rfl)
    (he (5/2) (by norm_num))
  have hc := directed_of_full (e:=1) hh (by norm_num : (0:ℝ)<17/5) hj (Or.inl rfl)
    (he (17/5) (by norm_num))
  exact ⟨hj,ha.2,hb.2,hc.1,hc.2⟩

end YongLi
