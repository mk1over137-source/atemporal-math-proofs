module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
-- The exhaustion at zero adapts G. K. Pálsson, LO_C0_Z_Deficit.lean, v1.1,
-- Apache-2.0 (see LICENSE, NOTICE and PALSSON-NOTICE in the repository root).
-- Modified for the sharper U kernel.
public import LiVarianceDifferential

@[expose] public section

/-!
# Recovering the deficit from the first moment

Integrate on an interval whose lower endpoint is positive. Nonnegativity of the primitive
gives a uniform estimate as that endpoint decreases to zero.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Weight the first moment by distance from the upper charge and a cube-root factor. -/
def kernel (h : R3 → ℝ) (u t : ℝ) := t^(1/3:ℝ)*(1-t/u)*U h t

/-- Primitive in the integration variable `t`, with upper charge `u` fixed. -/
def primitive (h : R3 → ℝ) (u t : ℝ) :=
  (9/2)*(D h t + (t⁻¹ - u⁻¹)*fluxD h t)

variable {u : ℝ}

/-- Differentiate the combination of the deficit and its flux to obtain the kernel. -/
theorem primitive_deriv (hh : PositiveDensity h cap decay) (ht : t ∈ Ioo 0 (raw.mass h))
    (hu : 0 < u) : HasDerivAt (primitive h u) (kernel h u t) t := by
  have ht0 := ht.1
  apply (((D_deriv hh ht).add
    (((hasDerivAt_inv ht0.ne').sub_const u⁻¹).mul (fluxD_deriv hh ht))).const_mul
      (9/2:ℝ)).congr_deriv
  unfold kernel
  rw [show (4/3:ℝ) = 1/3+1 by norm_num, Real.rpow_add_one ht0.ne']
  field_simp
  ring

/-- The kernel is nonnegative between zero and the upper charge. -/
theorem kernel_nonneg (hh : PositiveDensity h cap decay) (hu : u ∈ Ioo 0 (raw.mass h))
    (ht : t ∈ Ioc 0 u) : 0 ≤ kernel h u t :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
    (sub_nonneg.mpr ((div_le_one hu.1).mpr ht.2)))
    (moment_nonneg hh ⟨ht.1,ht.2.trans_lt hu.2⟩).1

/-- The deficit and flux terms of the primitive are nonnegative below the upper charge. -/
theorem primitive_nonneg (hh : PositiveDensity h cap decay) (hu : u ∈ Ioo 0 (raw.mass h))
    (ht : t ∈ Ioc 0 u) : 0 ≤ primitive h u t :=
  mul_nonneg (by norm_num) (add_nonneg (D_nonneg hh ht.1)
    (mul_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hu.1 ht.1).mpr ht.2))
      (fluxD_nonneg hh ⟨ht.1,ht.2.trans_lt hu.2⟩)))

/-- The integral over a truncated charge interval is bounded independently of its positive
lower endpoint. -/
theorem local_deficit (hh : PositiveDensity h cap decay) (hu : u ∈ Ioo 0 (raw.mass h))
    (hs : 0 < s) (hsu : s ≤ u) :
    IntegrableOn (kernel h u) (Ioc s u) ∧ (∫ t in Ioc s u, kernel h u t) ≤ 9/2*D h u := by
  have hwin {x : ℝ} (hx : x ∈ Icc s u) : x ∈ Ioo 0 (raw.mass h) :=
    ⟨hs.trans_le hx.1,hx.2.trans_lt hu.2⟩
  have hc : ContinuousOn (kernel h u) (Icc s u) := by
    intro x hx
    have hcU := (U_deriv hh (hwin hx)).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := norm_num)
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := u) (fun t ht => by
      rw [uIcc_of_le hsu] at ht
      exact primitive_deriv hh (hwin ht) hu.1)
    (hc.intervalIntegrable_of_Icc hsu)
  have hp : primitive h u u = 9/2*D h u := by simp [primitive]
  rw [intervalIntegral.integral_of_le hsu, hp] at hi
  exact hi.le.trans (sub_le_self _ (primitive_nonneg hh hu ⟨hs,hsu⟩))

/-- Li (4), including the improper integral at zero charge. -/
theorem D_lower (hh : PositiveDensity h cap decay) (hu : u ∈ Ioo 0 (raw.mass h)) :
    IntegrableOn (kernel h u) (Ioo 0 u) ∧
    2/9 * (∫ t in Ioo 0 u, kernel h u t) ≤ D h u := by
  let δ := fun n : ℕ => u * (((n:ℝ)+1)⁻¹)
  have hu0 := hu.1
  have hδ0 (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδu (n : ℕ) : δ n ≤ u :=
    mul_le_of_le_one_right hu0.le
      ((inv_le_one₀ (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [δ, Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hn).const_mul u
  have hi : IntegrableOn (kernel h u) (Ioc 0 u) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 9/2*D h u)
      (fun n => (local_deficit hh hu (hδ0 n) (hδu n)).1) hδ
    exact Eventually.of_forall fun n => by
      have heq : (∫ t in Ioc (δ n) u, ‖kernel h u t‖) = ∫ t in Ioc (δ n) u, kernel h u t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          Real.norm_of_nonneg (kernel_nonneg hh hu ⟨(hδ0 n).trans ht.1, ht.2⟩)
      rw [heq]
      exact (local_deficit hh hu (hδ0 n) (hδu n)).2
  let g := (Ioc 0 u).indicator (kernel h u)
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  have hglim : Tendsto (fun n => ∫ t in δ n..u, g t) atTop (𝓝 (∫ t in (0:ℝ)..u, g t)) := by
    have hc : Continuous (fun s : ℝ => -(∫ t in u..s, g t)) :=
      (intervalIntegral.continuous_primitive (fun _ _ => hgi.intervalIntegrable) u).neg
    have hl := hc.continuousAt.tendsto.comp hδ
    simpa only [Function.comp_def, intervalIntegral.integral_symm (a := u)] using hl
  have heI {s : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
      (∫ t in s..u, g t) = ∫ t in Ioc s u, kernel h u t := by
    rw [intervalIntegral.integral_of_le hsu]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      indicator_of_mem (show t ∈ Ioc (0:ℝ) u from ⟨hs.trans_lt ht.1, ht.2⟩) _
  rw [heI le_rfl hu0.le] at hglim
  have hbound := le_of_tendsto hglim (Eventually.of_forall fun n => by
    rw [heI (hδ0 n).le (hδu n)]
    exact (local_deficit hh hu (hδ0 n) (hδu n)).2)
  rw [integral_Ioc_eq_integral_Ioo] at hbound
  exact ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (f := kernel h u)).mp hi, by linarith only [hbound]⟩

end LiVariance
