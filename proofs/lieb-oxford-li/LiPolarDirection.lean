module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §5. Proofs assisted by OpenAI Codex.
public import LiPolarIntegral

@[expose] public section

/-!
# Directional comparison beyond the bisector

On a ray pointing into the active cap, compare the radial energy with the loss outside
the winner cell. The resulting cubic lower bound extends by zero to all directions.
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

/-- When the clipped radius is smaller than the local scale, some site realizes twice that
radius as its distance to the given site. -/
theorem polar_neighbor (hh : PositiveDensity h cap decay) (X : Config N) (i : Fin N)
    (hb : radiusRatio h X i < 1) :
    ∃ j : Fin N, ‖X j-X i‖ = 2*scale h (X i)*radiusRatio h X i := by
  have hs := (polar_scale hh (X i)).1
  have hl : cellRadius h X i < scale h (X i) := (div_lt_one hs).mp hb
  obtain ⟨j,_,he⟩ := Finset.exists_mem_eq_inf' (s:=Finset.univ) ⟨i,Finset.mem_univ i⟩
    (fun k => if k = i then scale h (X i) else min (scale h (X i)) (‖X i-X k‖/2))
  refine ⟨j,?_⟩
  change cellRadius h X i = _ at he
  split at he
  · exact (hl.ne he).elim
  have ha : ‖X i-X j‖/2 < scale h (X i) := by
    by_contra! hle
    exact hl.ne (he.trans (min_eq_left hle))
  rw [min_eq_right ha.le] at he
  rw [norm_sub_rev,radiusRatio,he]
  field_simp

/-- The full ray integral of the rescaled loss controls half the radial energy from the bisector
to a radius of unit charge. -/
theorem polar_dominates (ht : TrialDensity h cap decay) (n : S₂)
    (hb : 0 < β) (hξ : 0 < ξ) (hd : ‖X j-X i‖ = 2*scale h (X i)*β)
    (hc : inner ℝ n.val (X j-X i) = ‖X j-X i‖*ξ)
    (hi : Integrable (polarLine (polarDensity h X i) n) dr)
    {R : ℝ} (hR : β/ξ ≤ R) (he : Q n.val (ratio h (X i)) R = 1) :
    (1/2)*(∫ t in (β/ξ)..R, energy (Q n.val (ratio h (X i))) t) ≤
      ∫ t in Ioi (0:ℝ), polarLine (polarDensity h X i) n t := by
  have hs := (polar_scale ht.positive (X i)).1
  have hn : ‖n.val‖ = 1 := norm_eq_of_mem_sphere n
  have hr := div_pos hb hξ
  have hu : Ioo (β/ξ) R ⊆ Ioi 0 := fun _ hu => hr.trans hu.1
  have hv (u : ℝ) : 0 ≤ polarLine (polarDensity h X i) n u :=
    mul_nonneg (by positivity) (polar_density_nn ht X i _)
  have hi' : IntegrableOn (polarLine (polarDensity h X i) n) (Ioi (0:ℝ)) := hi
  rw [intervalIntegral.integral_of_le hR,integral_Ioc_eq_integral_Ioo,← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hi' (ae_of_all _ hv) (Eventually.of_forall hu))
  apply integral_mono_of_nonneg _ (hi'.mono_set hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u h'
    have ht' := bisector hs hb hξ hd hc h'.1
    rw [norm_sub_rev, norm_sub_rev _ (X i)] at ht'
    have hL := gradient_le_losing_of_closer ht ht'
    have hE := polar_energy ht (X i) hn (hr.trans h'.1) h'.2 he
    simp only [polarLine,polarDensity,← mul_smul]
    linarith only [hE,mul_le_mul_of_nonneg_left hL
      (show 0 ≤ u^2*(scale h (X i))^4 by positivity)]
  · exact ae_of_all _ fun u => by dsimp only [energy]; positivity

/-- Cubic lower bound for a ray with direction cosine `x`, vanishing outside the cap of width
`m`. -/
def capCost (m x : ℝ) := 27/32 * (max (m-1+x) 0)^3

/-- For a ray with integrable loss, the cap cost is a lower bound for its radial loss integral. -/
theorem polar_line_lower (ht : TrialDensity h cap decay) (n : S₂)
    (hb : 0 < β)
    (hm : m = margin β (positiveAmp h (X i))
      (√(Pdir (-1) (5/2) h (X i))) (uncapped h (X i)))
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hξ : ξ ≤ 1) (hd : ‖X j-X i‖ = 2*scale h (X i)*β)
    (hc : inner ℝ n.val (X j-X i) = ‖X j-X i‖*ξ)
    (hi : Integrable (polarLine (polarDensity h X i) n) dr) :
    capCost m ξ ≤ ∫ t in Ioi (0:ℝ), polarLine (polarDensity h X i) n t := by
  unfold capCost
  rcases lt_or_ge (1-m) ξ with hu|hu
  · rw [max_eq_left (by linarith : 0 ≤ m-1+ξ)]
    have hξ' : 0 < ξ := by linarith
    have hn : ‖n.val‖ = 1 := norm_eq_of_mem_sphere n
    rw [hm] at hm0 hu ⊢
    obtain ⟨R,hR,he,hv⟩ := tangent_energy (rescaledSite ht.positive (X i)) hn
      (polar_moments hn) hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (uncapped_nonneg _ _) hm0 hu hξ
    linarith only [hv, polar_dominates ht n hb hξ' hd hc hi hR.1 he]
  · rw [max_eq_right (by linarith : m-1+ξ ≤ 0),zero_pow (by decide : 3 ≠ 0),mul_zero]
    exact integral_nonneg (fun _ => mul_nonneg (by positivity) (polar_density_nn ht X i _))

end YongLi
