module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §3. Proofs assisted by OpenAI Codex.
public import LiJensenRadial

@[expose] public section

/-!
Two scalar forms of the unit-charge function separate the variance and tail terms in the ball
average.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2 LiebOxford.Blueprint.T2O
noncomputable section
namespace YongLi
local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay : ℝ}

/-- Express the unit-charge function using the clipped value and a linear correction. -/
theorem phi_unit (v : ℝ) :
    phiCharge 1 v = (min v 1)^2 - 2 * min v 1 + 2*v := by
  unfold phiCharge
  rcases le_total v 1 with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Separate the squared shortfall below one from the affine part of the unit-charge function. -/
theorem phi_affine (v : ℝ) : phiCharge 1 v = max (1-v) 0 ^ 2 - 1 + 2*v := by
  rw [phi_unit]
  rcases le_total v 1 with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    ring

/-- The mean squared pair difference divided by two equals the second moment minus the squared
mean. -/
theorem disk_variance {g : R3 → ℝ} (hg : Continuous g) :
    1/2 * (∫ p : R3 × R3, (g p.1 - g p.2)^2 ∂disk.prod disk) =
      (∫ w, (g w)^2 ∂disk) - (∫ w, g w ∂disk)^2 := by
  have hg1 := disk_integrable hg
  have hg2 : Integrable (fun z => (g z)^2) disk := disk_integrable (hg.pow 2)
  simp_rw [show ∀ u v : ℝ, (u-v)^2 = u^2 + v^2 - 2*(u*v) by intros; ring]
  erw [integral_sub ((hg2.comp_fst disk).add (hg2.comp_snd disk))
      ((hg1.mul_prod hg1).const_mul 2),
    integral_add (hg2.comp_fst disk) (hg2.comp_snd disk),integral_const_mul,integral_prod_mul,
    integral_fun_fst (fun x => (g x)^2),integral_fun_snd (fun x => (g x)^2),probReal_univ, one_smul]
  ring

/-- Ball average of the untruncated density multiplied by the cube of the scale. -/
def meanScaled (h : R3 → ℝ) (a t : ℝ) (x : R3) :=
  ∫ z, t^3 * h (x+(a*t) • z) ∂disk

/-- At each center and scale, the variance and tail terms exactly account for the difference
between the average charge function and its value at the mean. -/
theorem jensen_point (hh : PositiveDensity h cap decay) (a t : ℝ) (x : R3) :
    Kv h a t x + Ktail h a t x + phiCharge 1 (meanScaled h a t x) =
      ∫ z, phiCharge 1 (t^3 * h (x+(a*t) • z)) ∂disk := by
  let f := fun z : R3 => t^3 * h (x+(a*t) • z)
  let g := fun z : R3 => min (f z) 1
  have hc := hh.smooth.continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hf1 := disk_integrable hf
  have hg1 := disk_integrable hg
  have hg2 : Integrable (fun z => (g z)^2) disk := disk_integrable (hg.pow 2)
  have hk : Kv h a t x = (∫ z, (g z)^2 ∂disk) - (∫ z, g z ∂disk)^2 := disk_variance hg
  have hl : (∫ z, phiCharge 1 (f z) ∂disk) =
      (∫ z, (g z)^2 ∂disk) - 2 * (∫ z, g z ∂disk) + 2 * (∫ z, f z ∂disk) := by
    simp_rw [phi_unit]
    change (∫ z, (g z)^2 - 2*g z + 2*f z ∂disk) = _
    erw [integral_add (hg2.sub (hg1.const_mul 2)) (hf1.const_mul 2),
      integral_sub hg2 (hg1.const_mul 2),integral_const_mul, integral_const_mul]
  erw [hk,phi_affine,hl]
  change _ + ((1 - ∫ z, g z ∂disk)^2 - (max (1 - ∫ z, f z ∂disk) 0)^2) +
    (max (1 - ∫ z, f z ∂disk) 0 ^ 2 - 1 + 2 * ∫ z, f z ∂disk) = _
  ring

end YongLi
