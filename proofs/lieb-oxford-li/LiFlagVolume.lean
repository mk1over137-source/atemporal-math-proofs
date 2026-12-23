module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §4. Proofs assisted by OpenAI Codex.
public import LiFlagVolumeIntegral
public import LiFlagVolumeLinear

@[expose] public section

/-!
Compare each flag simplex with its intersection with the unit ball by evaluating radial
integrals on the standard simplex.
-/

open MeasureTheory Set Metric Filter LiSimplex
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space

/-- The standard simplex has volume one sixth. -/
theorem flag_unrestricted : 6 * volume.real stdFlag = 1 := by
  have he := flag_chart_integral (fun _ => 1) (integrableOn_const
    stdFlag_compact.measure_lt_top.ne)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  exact he.trans normalized

/-- Along a ray the indicator of the unit-ball cut shortens the radial interval to its cutoff. -/
theorem flag_ray (p q r : R3) (t u : ℝ) :
    (∫ b in (0:ℝ)..1, 3*b^2*(flagCut p q r).indicator (fun _ => (1:ℝ)) (chart ![b,t,u])) =
      ∫ b in (0:ℝ)..stop p q r t u, 3*b^2 := by
  have hs : 0 < stop p q r t u := by unfold stop; positivity
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs.le,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  have he : b ∈ Ioc 0 (stop p q r t u) ↔ b ∈ Ioc (0:ℝ) 1 ∧ chart ![b,t,u] ∈ flagCut p q r := by
    have hc : chart ![b,t,u] ∈ flagCut p q r ↔ ‖b • face p q r t u‖ ≤ 1 := by
      rw [flagCut,mem_preimage,mem_closedBall,dist_zero_right,flagMap,chart_apply]
      rfl
    rw [hc]
    exact ⟨fun h => let h' := (stop_iff p q r t u h.1.le).mp h.2
                    ⟨⟨h.1,h'.1⟩,h'.2⟩,
      fun h => ⟨h.1.1,(stop_iff p q r t u h.1.1.le).mpr ⟨h.1.2,h.2⟩⟩⟩
  by_cases hb : b ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hb]
    by_cases hv : chart ![b,t,u] ∈ flagCut p q r
    · rw [indicator_of_mem hv, indicator_of_mem (he.mpr ⟨hb,hv⟩),mul_one]
    · rw [indicator_of_notMem hv, indicator_of_notMem (he.not.mpr (fun h => hv h.2)),mul_zero]
  · rw [indicator_of_notMem hb,indicator_of_notMem (he.not.mpr (fun h => hb h.1))]

/-- Integrate the radial cutoffs to obtain six times the volume of the cut in coefficient
space. -/
theorem flag_restricted (p q r : R3) :
    6 * volume.real (stdFlag ∩ flagCut p q r) =
      average (fun t u => ∫ b in (0:ℝ)..stop p q r t u, 3*b^2) := by
  have hi : IntegrableOn (fun _ : Coord => (1:ℝ)) stdFlag :=
    integrableOn_const stdFlag_compact.measure_lt_top.ne
  have he := flag_chart_integral _ (hi.indicator (flagCut_measurable p q r))
  rw [setIntegral_indicator (flagCut_measurable p q r),setIntegral_const,smul_eq_mul,mul_one] at he
  simp_rw [flag_ray] at he
  exact he

/-- The density bound for one flag simplex cut by the unit ball. The
Gram inequality is automatic from the projection and distance lemmas.
No linear independence is needed, since singular flags have volume zero. -/
theorem simplex_volume (p q r : R3)
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x+y+z)^2+(y+z)^2/3+z^2/6 ≤ ‖x • p + y • q + z • r‖^2) :
    raw.space.real (flagSimplex p q r ∩ closedBall (0:R3) 1) ≤
      0.78 * raw.space.real (flagSimplex p q r) := by
  have hk := (flag_restricted p q r).trans_lt (gram_fraction h)
  rw [flag_cut_volume,flag_volume,mul_left_comm (0.78:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hk,flag_unrestricted]) (flagFactor_nonneg p q r)

end YongLi
