module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianSlice

@[expose] public section

/-!
# Constitutive law of the meridian stress

The penalty is flat on the entire unit disk, so its composition with
the gradient magnitude is smooth even at zero. Convexity and the
quadratic term give the strict stress inequality away from zero.
-/

open Metric Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Neumann
local notation "H" => ℝ × ℝ

/-- Plate energy law evaluated at the Euclidean norm of the two gradient components. -/
def meridianLaw (n : ℕ) (p : H) : ℝ := plateLaw n (Real.sqrt (p.1^2+p.2^2))

/-- Scalar multiplier of the gradient in the plate flux. -/
def meridianFactor (n : ℕ) (p : H) : ℝ :=
  1 + (n+1:ℝ) * plateSlope (Real.sqrt (p.1^2+p.2^2)) / Real.sqrt (p.1^2+p.2^2)

private theorem meridianLaw_flat (n : ℕ) {p : H} (h : p.1^2+p.2^2 = 0) :
    meridianLaw n =ᶠ[𝓝 p] (fun z : H => (1/2:ℝ) * (z.1^2+z.2^2)) := by
  have hc : ContinuousAt (fun z : H => z.1^2+z.2^2) p := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show p.1^2+p.2^2 < 1 by linarith))] with z hz
  have hq : Real.sqrt (z.1^2+z.2^2) ≤ 1 :=
    ((Real.sqrt_lt (by positivity) zero_le_one).mpr (by simpa using hz)).le
  rw [meridianLaw,plateLaw,plateH_zero hq,Real.sq_sqrt (by positivity)]
  ring

theorem meridianLaw_smooth (n : ℕ) : ContDiff ℝ ∞ (meridianLaw n) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p.1^2+p.2^2 = 0
  · exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) (meridianLaw_flat n h)
  · have hs : ContDiffAt ℝ ∞ (fun z : H => z.1^2+z.2^2) p := by fun_prop
    have hg : ContDiff ℝ ∞ (plateLaw n) :=
      ((contDiff_id.pow 2).div_const 2).add (contDiff_const.mul plateH_smooth)
    exact hg.contDiffAt.comp p (hs.sqrt h)

theorem meridianLaw_fderiv (n : ℕ) (p y : H) :
    fderiv ℝ (meridianLaw n) p y = meridianFactor n p * (p.1*y.1 + p.2*y.2) := by
  have hs := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  by_cases h : p.1^2+p.2^2 = 0
  · have hf := hs.const_mul (1/2:ℝ)
    simp only [Pi.add_apply] at hf
    rw [(meridianLaw_flat n h).fderiv_eq,hf.fderiv]
    norm_num [meridianFactor,h]
    ring
  · let q := Real.sqrt (p.1^2+p.2^2)
    have hq : 0 < q := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
    have hd : HasDerivAt (plateLaw n) (q + (n+1:ℝ)*plateSlope q) q := by
      convert! (((hasDerivAt_id' q).pow 2).div_const 2).add
        ((plateH_hasDerivAt q).const_mul (n+1:ℝ)) using 1
      norm_num
    have hf := hd.comp_hasFDerivAt p (hs.sqrt h)
    change fderiv ℝ (plateLaw n ∘ (fun z : H => Real.sqrt (z.1^2+z.2^2))) p y = _
    simp only [Pi.add_apply] at hf
    rw [hf.fderiv]
    norm_num [meridianFactor]
    unfold q at *
    field_simp

private theorem plateH_upper (q : ℝ) (hq : 0 < q) : plateH q ≤ q * plateSlope q := by
  have hi := plateH_convex.slope_le_of_hasDerivWithinAt (mem_univ 0) (mem_univ q) hq
    (plateH_hasDerivAt q).hasDerivWithinAt
  rw [slope_def_field,plateH_zero zero_le_one,sub_zero,sub_zero,div_le_iff₀ hq] at hi
  exact hi.trans_eq (mul_comm _ _)

theorem meridianLaw_strict (n : ℕ) (p : H) (hp : 0 < p.1^2+p.2^2) :
    0 < meridianLaw n p ∧ meridianLaw n p < meridianFactor n p * (p.1^2+p.2^2) := by
  let q := Real.sqrt (p.1^2+p.2^2)
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  have hsq : q^2 = p.1^2+p.2^2 := Real.sq_sqrt hp.le
  change 0 < plateLaw n q ∧ plateLaw n q < (1 + (n+1:ℝ)*plateSlope q/q)*(p.1^2+p.2^2)
  rw [← hsq,plateLaw]
  constructor
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (plateH_nonneg _))
  · calc
      _ < q^2 + (n+1:ℝ) * (q * plateSlope q) :=
        add_lt_add_of_lt_of_le (by nlinarith)
          (mul_le_mul_of_nonneg_left (plateH_upper q hq) (by positivity))
      _ = _ := by field_simp

theorem meridianLaw_energy (n : ℕ) (p : H) :
    meridianLaw n p ≤ meridianFactor n p * (p.1^2+p.2^2) := by
  rcases (show 0 ≤ p.1^2+p.2^2 by positivity).eq_or_lt with h|h
  · simp [meridianLaw,plateLaw,h.symm,plateH_zero zero_le_one]
  · exact (meridianLaw_strict n p h).2.le

/-- Field data still required from the elliptic solution. The energy and
its slope are determined by the plate law. -/
structure MeridianField (B r t δ : ℝ) (n : ℕ) where
  hr : 0 ≤ r
  ht : 0 ≤ t
  hδ : 0 < δ
  hrB : r+δ < B
  htB : t+δ < B
  hsep : 2*δ < r+t
  /-- Stress potential for the plate energy law. -/
  P : H → ℝ
  /-- Radial component of the plate gradient. -/
  U : H → ℝ
  /-- Axial component of the plate gradient. -/
  W : H → ℝ
  hU : ContinuousOn U (meridianSet B r t δ)
  hW : ContinuousOn W (meridianSet B r t δ)
  stress : ∀ x ∈ meridianSet B r t δ, HasFDerivWithinAt P
    (meridianStress x.1 (meridianLaw n (U x,W x)) (meridianFactor n (U x,W x)) (U x) (W x))
    (meridianSet B r t δ) x
  nonvanishing : ∀ x ∈ meridianSet B r t δ, 0 < x.1 →
    δ^2 < meridianSq r x → δ^2 < meridianSq (-t) x → 0 < (U x)^2 + (W x)^2
  outer : ∀ x ∈ meridianSet B r t δ, meridianSq 0 x = B^2 →
    x.1 * U x + x.2 * W x = 0
  inner : ∀ c, c = r ∨ c = -t → ∀ x ∈ meridianSet B r t δ, meridianSq c x = δ^2 →
    x.1 * W x = (x.2-c) * U x

namespace MeridianField
variable {B r t δ : ℝ} {n : ℕ} (M : MeridianField B r t δ n)

/-- Meridian data obtained by evaluating the plate energy and flux at the given field. -/
def data : MeridianData B r t δ where
  hr := M.hr
  ht := M.ht
  hδ := M.hδ
  hrB := M.hrB
  htB := M.htB
  hsep := M.hsep
  P := M.P
  F x := meridianLaw n (M.U x,M.W x)
  A x := meridianFactor n (M.U x,M.W x)
  U := M.U
  W := M.W
  stress := M.stress
  energy x _ := meridianLaw_energy n (M.U x,M.W x)
  strict x hx hp hr ht :=
    meridianLaw_strict n (M.U x,M.W x) (M.nonvanishing x hx hp hr ht)
  outer := M.outer
  inner := M.inner

/-- Differentiable energy law for the associated meridian data. -/
def law : M.data.Mechanics where
  G := meridianLaw n
  smooth := (meridianLaw_smooth n).of_le (by simp)
  hU := M.hU
  hW := M.hW
  base _ _ := rfl
  slope x _ y := meridianLaw_fderiv n (M.U x,M.W x) y

end MeridianField
end Neumann
