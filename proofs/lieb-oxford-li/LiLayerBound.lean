module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiLayerCompact

@[expose] public section

/-!
# Exhaustion of the open charge interval

Uniform bounds on compact intervals give integrability and the same bound over all interior
charge levels.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Exhaustion from both ends. Avoids a derivative at the full-mass endpoint. -/
theorem exhaust_charges {f : ℝ → ℝ} {b : ℝ}
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ f x)
    (hi : ∀ x y, 0 < x → x ≤ y → y < 1 → IntegrableOn f (Ioc x y) ∧
      (∫ u in Ioc x y, f u) ≤ b) :
    IntegrableOn f (Ioo 0 1) ∧ (∫ u in Ioo (0:ℝ) 1, f u) ≤ b := by
  let l := fun n : ℕ => ((n:ℝ)+2)⁻¹
  let r := fun n => 1 - l n
  have hl (n) : 0 < l n := by unfold l; positivity
  have hu (n) : r n < 1 := sub_lt_self _ (hl n)
  have hlr (n) : l n ≤ r n := by
    have hs : l n ≤ 1/2 := by
      rw [one_div]
      exact (inv_le_inv₀ (by positivity : 0 < (n:ℝ)+2) (by norm_num)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
    unfold r
    linarith
  have ha : Tendsto l atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb : Tendsto r atTop (𝓝 1) := by simpa [r] using ha.const_sub 1
  have ht (n) := hi _ _ (hl n) (hlr n) (hu n)
  have hfi : IntegrableOn f (Ioc 0 1) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded (I:=b) (fun n => (ht n).1) ha hb
    exact Eventually.of_forall fun n => by
      have heq : (∫ u in Ioc (l n) (r n), ‖f u‖) = ∫ u in Ioc (l n) (r n), f u :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx =>
          Real.norm_of_nonneg (hp x ⟨(hl n).trans hx.1,hx.2.trans_lt (hu n)⟩)
      rw [heq]
      exact (ht n).2
  have hlim := (aecover_Ioc_of_Ioc ha hb).integral_tendsto_of_countably_generated hfi
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (f:=f)).mp hfi,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo]
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc (hl n).le (hu n).le)]
  exact (ht n).2

/-- The integrated layer bound in Li's Proposition 2, including mass exactly one. -/
theorem rate_bound (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h) :
    IntegrableOn (rate h) (Ioo (0:ℝ) 1) ∧
    (∫ s in Ioo (0:ℝ) 1, rate h s) ≤ 27/4 * ∫ a in Ioo tau 1, (1-a^4)*D h (a^3) := by
  apply exhaust_charges (fun _ => rate_nonneg hh hm)
  intro s t hs hst ht
  exact ⟨rate_int hh hs (ht.trans_le hm),compact_rate hh hm hs hst ht⟩

end LiVariance
