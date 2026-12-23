module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §5. Proofs assisted by OpenAI Codex.
public import LiPolarDirection

@[expose] public section

/-!
# From cap integrals to overlap loss

Average the directional estimates over the unit sphere. A positive margin selects a
neighbour that determines the cap. For the other sites nonnegativity suffices.
-/

open MeasureTheory Set Metric Filter
open scoped Topology Gradient ENNReal RealInnerProductSpace
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
open LiebOxford.BlueprintVerify.ObstacleLift
open Neumann.YongLi.Overlap
noncomputable section
namespace YongLi

local notation "ν" => Units.raw.space
local notation "S₂" => Metric.sphere (0:R3) 1
local notation "Q" => Neumann.YongLi.Overlap.tangent
variable {N : ℕ} {h : R3 → ℝ} {cap decay s t : ℝ} {ω : R3}

local notation "Ω" => unitSphereMeasure
local notation "dr" => volume.restrict (Ioi (0:ℝ))
variable {X : Config N} {i j : Fin N} {β ξ m : ℝ}

/-- Integrating the cubic cap cost over the unit sphere gives a lower bound of `27/256` times
the fourth power of the margin. -/
theorem cap_cost_integral (hm : 0 < m) (hm1 : m ≤ 1) {d : R3} (hd : ‖d‖ = 1) :
    27/256*m^4 ≤ ∫ n : S₂, capCost m (inner ℝ d n.val) ∂Ω := by
  have hc : Continuous (capCost m) := by unfold capCost; fun_prop
  rw [cosine_law hd hc]
  have h1 : Continuous (fun x => 2 * capCost m x) := by fun_prop
  have h2 := cap_integral hm (h1.intervalIntegrable _ _) (by
    intro ξ hξ
    unfold capCost
    rw [max_eq_left (by linarith only [hξ.1] : 0 ≤ m-1+ξ)]
    exact le_of_eq (by ring))
  have h3 : (∫ u in (1-m)..1, capCost m u) ≤ ∫ u in (-1:ℝ)..1, capCost m u :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (ae_of_all _ fun _ => by unfold capCost; positivity) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  linarith only [h2,h3]

/-- For a site with positive margin, integrate the directional lower bounds to control the
fourth power of the margin by the scaled overlap loss. -/
theorem polar_cap (ht : TrialDensity h cap decay) (hx : Function.Injective X) (i : Fin N)
    (hm : m = margin (radiusRatio h X i) (positiveAmp h (X i))
      (√(Pdir (-1) (5/2) h (X i))) (uncapped h (X i)))
    (hm0 : 0 < m) : 27/256*m^4 ≤ scale h (X i) * L h X i := by
  have hb := (clipped_distance ht.positive hx i).1
  obtain ⟨h1,_,_,hl,_,he⟩ := cap_range hb
    (show 0 ≤ positiveAmp h (X i) from Real.sqrt_nonneg _) (uncapped_nonneg _ _)
    (hm0.trans_eq hm)
  have hm1 : m ≤ 1 := by
    rw [hm,margin,he]
    linarith only [hl,pow_pos hb 3]
  obtain ⟨j,hj⟩ := polar_neighbor ht.positive X i h1
  let v := X j-X i
  have hv : 0 < ‖v‖ := hj.symm ▸ mul_pos (mul_pos (by norm_num)
    (polar_scale ht.positive (X i)).1) hb
  let d := ‖v‖⁻¹ • v
  have hd : ‖d‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hv)
  obtain ⟨hf,hi,hI⟩ := polar_density ht hx i
  obtain ⟨ha,hb',hc⟩ := polar_average hf hi (polar_density_nn ht X i)
  rw [← hI,← hc]
  refine (cap_cost_integral hm0 hm1 hd).trans ?_
  refine integral_mono_ae (A.sphere_integrable (by unfold capCost;fun_prop)) hb' ?_
  filter_upwards [ha] with n hn
  have hξ : inner ℝ d n.val ≤ 1 := by
    have hu := real_inner_le_norm d n.val
    simpa [hd,norm_eq_of_mem_sphere n] using hu
  have hcos : inner ℝ n.val (X j-X i) = ‖X j-X i‖ * inner ℝ d n.val := by
    change inner ℝ n.val v = ‖v‖ * inner ℝ (‖v‖⁻¹ • v) n.val
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul,real_inner_comm]
  exact polar_line_lower ht n hb hm hm0 hm1 hξ hj hcos hn

/-- The full tangent-ball bound in physical coordinates, including the
ordinary nearest-site cap and the actual Pálsson residual, without extra
geometric or angular assumptions. -/
theorem overlap_unconditional (ht : TrialDensity h cap decay) : Overlap h := by
  intro n X hx i
  obtain ⟨_,he⟩ := clipped_distance ht.positive hx i
  have hm : b h X i - debit h (X i) = margin (radiusRatio h X i) (positiveAmp h (X i))
      (Real.sqrt (Pdir (-1) (5/2) h (X i))) (uncapped h (X i)) := by
    rw [margin, he, Neumann.YongLi.Overlap.loss, Real.sq_sqrt (pdir_nn _ _ _ _)]
    rfl
  rcases lt_or_ge 0 (b h X i - debit h (X i)) with hp|hp
  · rw [max_eq_left hp.le]
    exact polar_cap ht hx i hm hp
  · rw [max_eq_right hp,zero_pow (by decide : 4 ≠ 0),mul_zero]
    exact mul_nonneg (polar_scale ht.positive _).1.le (L_nonneg ht X i)

end YongLi
