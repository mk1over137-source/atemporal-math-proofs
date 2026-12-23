module
/-
Authors: mk1over137-source (ORCID iD 0009-0008-0270-2045)
-/
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Correction

@[expose] public section

/-!
The regular correction in elementary functions. The integral in the
classical formula has an antiderivative continuous at the lower endpoint.
-/

open Real Set Topology Filter InnerProductSpace
open scoped InnerProductSpace Laplacian

namespace Neumann
noncomputable section

private lemma hden {a r s : ℝ} (ha : |a| ≤ r) (hr : r < 1) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < 1-s*a ∧ 0 < 1 - 2*s*a + (s*r)^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  have h₀ := (abs_nonneg a).trans ha
  have h : 0 < 1-s*r := by nlinarith [hs.1, hs.2]
  constructor
  · nlinarith [hs.1]
  · nlinarith [mul_le_mul_of_nonneg_left h₂ hs.1, sq_pos_of_pos h]

private lemma qderiv {a r s : ℝ} (ha : |a| ≤ r) (hr : r < 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => -Real.log (1-t*a + Real.sqrt (1 - 2*t*a + (t*r)^2)))
      (regQuotient a r s) s := by
  obtain ⟨h₁,h₂⟩ := hden ha hr (Ioo_subset_Icc_self hs)
  have h₃ := Real.sqrt_pos.mpr h₂
  have h₄ := add_pos h₁ h₃
  have ht := hasDerivAt_id' s
  have hm : HasDerivAt (fun t => 1 - 2*t*a + (t*r)^2)
      (2 * (s*r^2 - a)) s := by
    convert (((ht.const_mul 2).mul_const a).const_sub 1).add
      ((ht.mul_const r).pow 2) using 1
    simp
    ring
  have hn : HasDerivAt (fun t => 1-t*a) (-a) s := by
    simpa using (ht.mul_const a).const_sub 1
  have hk := ((hn.add (hm.sqrt h₂.ne')).log h₄.ne').neg
  convert hk using 1
  unfold regQuotient regProfile
  have hs0 := hs.1
  dsimp
  have hsq := Real.sq_sqrt h₂.le
  generalize Real.sqrt (1 - 2 * s * a + (s * r)^2) = d at h₃ h₄ hsq ⊢
  field_simp
  nlinarith only [hsq]

theorem regValue_closed {a r : ℝ} (B : ℝ) (ha : |a| ≤ r) (hr : r < 1) :
    regValue B a r =
      (1 / Real.sqrt (1 - 2*a + r^2) - 1 + Real.log 2 -
        Real.log (1-a + Real.sqrt (1 - 2*a + r^2))) / B := by
  have hd : ContinuousOn (fun t => -Real.log (1-t*a + Real.sqrt (1 - 2*t*a + (t*r)^2)))
      (Icc (0:ℝ) 1) := by
    apply ContinuousOn.neg
    apply ContinuousOn.log (by fun_prop)
    intro s hs
    exact (add_pos_of_pos_of_nonneg (hden ha hr hs).1 (Real.sqrt_nonneg _)).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hd
    (fun _ hs => qderiv ha hr hs) (regQuotient_integrable ha le_rfl hr)
  unfold regValue regProfile
  rw [he]
  norm_num
  ring

end
end Neumann
