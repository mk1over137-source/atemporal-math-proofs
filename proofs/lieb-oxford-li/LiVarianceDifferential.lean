module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import LiVarianceMoments

@[expose] public section

/-!
# Charge derivatives of the deficit and variance moments

Two differential identities control the normalized moment and the derivative of the deficit.
The integration argument uses the signs of both quantities.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Li’s deficit at charge `s`, obtained by subtracting the normalized screening curve from
the density power integral. -/
def D (h : R3 → ℝ) (s : ℝ) := raw.power h - s ^ (-(2/3):ℝ) * raw.B h s

/-- The derivative of the deficit multiplied by the square of the charge on the interior
interval. -/
def fluxD (h : R3 → ℝ) (s : ℝ) :=
  s^(1/3:ℝ)*(2/3 * raw.B h s - s * deriv (raw.B h) s)

/-- The first moment divided by the two-thirds power of the charge. -/
def ratio (h : R3 → ℝ) (s : ℝ) := s^(-(2/3):ℝ)*U h s

/-- Rewrite a negative two-thirds power using the real cube root at a positive argument. -/
theorem cube_div {x : ℝ} (hx : 0 < x) : x ^ (-(2/3):ℝ) = x ^ (1/3:ℝ) / x := by
  rw [← Real.rpow_sub_one hx.ne']
  norm_num

/-- The derivative of `U` at an interior charge is determined by `U` and `E`. -/
theorem U_deriv (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    HasDerivAt (U h) ((2/3*U h s - 4/3*E h s)/s) s := by
  obtain ⟨_,_,_,_,hd,hd2,hd3⟩ := moments hh hs
  have hp := hs.1
  have h1 := ((hasDerivAt_const s (3:ℝ)).div (hasDerivAt_id' s) hp.ne').mul hd2
  have h2 := ((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_pow 2 s) (by positivity)).mul hd
  apply (((hd3.const_mul (-9/2)).sub h1).add h2).congr_deriv
  unfold U E
  norm_num
  field_simp
  ring

/-- Differentiating the normalized moment cancels the term involving `U`. -/
theorem ratio_deriv (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    HasDerivAt (ratio h) (-(4/3) * s^(-(5/3):ℝ) * E h s) s := by
  have hp := hs.1
  have hd := Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := -(2/3:ℝ))
  apply (hd.mul (U_deriv hh hs)).congr_deriv
  rw [show -(5/3:ℝ) = -(2/3)-1 by norm_num, Real.rpow_sub_one hp.ne']
  ring

/-- The normalized moment decreases weakly throughout the open charge interval. -/
theorem ratio_antitone (hh : PositiveDensity h cap decay) :
    AntitoneOn (ratio h) (Ioo 0 (raw.mass h)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht => (ratio_deriv hh ht).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    exact fun t ht => (ratio_deriv hh ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    rw [(ratio_deriv hh ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))
      (moment_nonneg hh ht).2.1

/-- The flux divided by the squared charge gives the derivative of the deficit. -/
theorem D_deriv (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    HasDerivAt (D h) (fluxD h s / s^2) s := by
  obtain ⟨_,_,_,_,hd,_⟩ := moments hh hs
  have hp := hs.1
  have hr := Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := -(2/3:ℝ))
  apply ((hasDerivAt_const s (raw.power h)).sub (hr.mul hd)).congr_deriv
  unfold fluxD
  rw [Real.rpow_sub_one hp.ne', cube_div hp]
  field_simp
  ring

/-- The derivative of the flux is a positive multiple of the first moment. -/
theorem fluxD_deriv (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    HasDerivAt (fluxD h) (2/9*s^(4/3:ℝ)*U h s) s := by
  obtain ⟨_,_,_,_,hd,hd2,_⟩ := moments hh hs
  have hp := hs.1
  have hr := Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p := (1/3:ℝ))
  apply (hr.mul ((hd.const_mul (2/3)).sub ((hasDerivAt_id' s).mul hd2))).congr_deriv
  unfold U
  rw [Real.rpow_sub_one hp.ne', show (4/3:ℝ) = 1/3+1 by norm_num, Real.rpow_add_one hp.ne']
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

/-- The screening estimate gives a nonnegative deficit at every positive charge. -/
theorem D_nonneg (hh : PositiveDensity h cap decay) (hs : 0 < s) : 0 ≤ D h s := by
  have hb := ((l9 hh).2.2 s hs).2.2.2.1.2
  unfold D
  have he := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hs.le (-(2/3:ℝ)))
  rw [mul_left_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, mul_one] at he
  exact sub_nonneg.mpr he

/-- The flux of the deficit is nonnegative at each interior charge. -/
theorem fluxD_nonneg (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    0 ≤ fluxD h s := by
  have hmon : MonotoneOn (fluxD h) (Ioo 0 (raw.mass h)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun t ht => (fluxD_deriv hh ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun t ht => (fluxD_deriv hh ht).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro t ht
      rw [(fluxD_deriv hh ht).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))
        (moment_nonneg hh ht).1
  have htlim : Tendsto (fun t : ℝ => -raw.power h*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => -raw.power h * t) := by fun_prop
    simpa only [mul_zero] using
      hc.continuousAt
        (x := (0:ℝ)) |>.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  apply le_of_tendsto htlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.1)] with t ht hu
  have ht0 : 0 < t := ht
  have hts : t < s := hu
  refine le_trans ?_ (hmon (show t ∈ Ioo 0 (raw.mass h) from ⟨ht0,hts.trans hs.2⟩) hs hts.le)
  have hb := ((l9 hh).2.2 t ht0).2.2.2
  have hp : 0 ≤ raw.B h t := hb.1.1.le
  have hq := mul_le_mul_of_nonneg_left hb.2.1.2 (Real.rpow_nonneg ht0.le (1/3:ℝ))
  rw [mul_left_comm, ← Real.rpow_add ht0, show (1/3:ℝ)+ (-(1/3)) = 0 by norm_num,
      Real.rpow_zero, mul_one] at hq
  unfold fluxD
  linarith only [mul_le_mul_of_nonneg_left hq ht0.le,
    mul_nonneg (Real.rpow_nonneg ht0.le (1/3:ℝ)) hp]

end LiVariance
