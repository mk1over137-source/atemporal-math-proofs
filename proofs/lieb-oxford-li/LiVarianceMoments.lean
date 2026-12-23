module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2 and Appendix A. Proofs assisted by OpenAI Codex.
public import LiVarianceSpatial

@[expose] public section

/-!
# Moments of the screening curve

The comparison of the zeroth moment with `B` turns the spatial integrals into upper
bounds expressed through charge derivatives. The last step passes from the pointwise
cross estimate to an inner product of derivatives in the Hilbert space.
-/

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

local notation "ν" => Units.raw.space
variable {h : R3 → ℝ} {cap decay s t : ℝ}

/-- Li’s first moment bound, expressed through the first two derivatives of the screening
curve. -/
def U (h : R3 → ℝ) (s : ℝ) : ℝ :=
  -9/2*d2 (raw.B h) s - 3/s * deriv (raw.B h) s + 1/s^2*raw.B h s

/-- Li’s second moment bound, involving the third derivative of the screening curve. -/
def E (h : R3 → ℝ) (s : ℝ) : ℝ :=
  27/8*s*d3 (raw.B h) s - 9/(2*s) * deriv (raw.B h) s + 2/s^2*raw.B h s

/-- Integrability, upper bounds and derivative identities at an interior charge. -/
theorem moments (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    Integrable (localU h s) ν ∧ Integrable (localE h s) ν ∧
    (∫ y, localU h s y ∂ν) ≤ U h s ∧ (∫ y, localE h s y ∂ν) ≤ E h s ∧
    HasDerivAt (raw.B h) (deriv (raw.B h) s) s ∧
    HasDerivAt (deriv (raw.B h)) (d2 (raw.B h) s) s ∧
    HasDerivAt (d2 (raw.B h)) (d3 (raw.B h) s) s := by
  obtain ⟨_,_,hi,_,h4,hB1,_,hB2,_⟩ := (l7 hh).2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
  have hd : HasDerivAt (raw.B h) ((2/3) * ∫ y, raw.q h s y * raw.S h s y ∂ν) s := by
    refine hB1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with t ht
    exact ((l9 hh).1 (mem_Ici.mpr (show (0 : ℝ) < t from ht).le)).symm
  have hi0 := (l10 hh).2.2 s hs
  obtain ⟨_,ht,hd3,_⟩ := (smoothThird hh).2.1 s hs
  have h0 := ((l10 hh).2.1 s hs.1.le).2
  rw [Units.H, ite_eq_left hs] at h0
  change (∫ y, raw.hKernel h s y ∂ν) / 1 ≤ _ at h0
  rw [div_one] at h0
  have h2 : d2 (raw.B h) s = _ := hB2.deriv
  have h3 : d3 (raw.B h) s = _ := hd3.deriv
  have hs0 := hs.1
  refine ⟨(h4.sub (hi.const_mul (2/s))).add (hi0.const_mul (1/s^2)),
     ((ht.const_mul s).sub (hi.const_mul (3/s))).add (hi0.const_mul (2/s^2)), ?_, ?_, ?_, ?_, ?_⟩
  · unfold localU U
    erw [integral_add (h4.sub (hi.const_mul (2/s))) (hi0.const_mul (1/s^2)),
      integral_sub h4 (hi.const_mul (2/s)),integral_const_mul,integral_const_mul,
      h2,hd.deriv]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 1/s^2)) _)
    exact le_of_eq (by ring)
  · unfold localE E
    erw [integral_add ((ht.const_mul s).sub (hi.const_mul (3/s))) (hi0.const_mul (2/s^2)),
      integral_sub (ht.const_mul s) (hi.const_mul (3/s)),integral_const_mul,integral_const_mul,
      integral_const_mul,h3,hd.deriv]
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2/s^2)) _)
    exact le_of_eq (by ring)
  · exact hd.differentiableAt.hasDerivAt
  · exact hB2.differentiableAt.hasDerivAt
  · exact hd3.differentiableAt.hasDerivAt

/-- Both moments are nonnegative and the first controls the derivative of the field. -/
theorem moment_nonneg (hh : PositiveDensity h cap decay) (hs : s ∈ Ioo 0 (raw.mass h)) :
    0 ≤ U h s ∧ 0 ≤ E h s ∧ ‖deriv (raw.Z h) s‖^2 ≤ 4/9*U h s := by
  obtain ⟨hu,_,hu',he',_⟩ := moments hh hs
  obtain ⟨hrep,hz,_⟩ := (l7 hh).2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
  have hgi := (memLp_two_iff_integrable_sq_norm hrep.1.aestronglyMeasurable).mp hrep.1
  refine ⟨le_trans (integral_nonneg fun y => (sq_nonneg _).trans (local_bounds hh hs y).1) hu',
    le_trans (integral_nonneg fun y => (local_bounds hh hs y).2) he',?_⟩
  rw [hz.deriv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, Y.represents_norm_sq_eq hrep]
  have h := (integral_mono hgi hu fun y => (local_bounds hh hs y).1).trans hu'
  linarith only [h]

/-- Integrated two-charge inequality. The field derivative contributes a factor of two thirds
for each charge. -/
theorem field_cross (hh : PositiveDensity h cap decay)
    (hs : s ∈ Ioo 0 (raw.mass h)) (ht : t ∈ Ioo 0 (raw.mass h)) (hst : s ≤ t) :
    9/4 * inner ℝ (deriv (raw.Z h) s) (deriv (raw.Z h) t) ≤
      (1-29/100)*U h s + (29/100)*U h t + (4/25)*E h s := by
  obtain ⟨hrep,hz,_⟩ := (l7 hh).2.2.2.2.2.2.2.2.2.2.2.2 s hs.1
  obtain ⟨hrep',hz',_⟩ := (l7 hh).2.2.2.2.2.2.2.2.2.2.2.2 t ht.1
  obtain ⟨hu,he,hu',he',_⟩ := moments hh hs
  obtain ⟨hv,_,hv',_⟩ := moments hh ht
  have hi1 := hu.const_mul (1-29/100)
  have hi2 := hv.const_mul (29/100)
  have hi3 := he.const_mul (4/25)
  have hbound := integral_mono (T2.B.memLp_two_integrable_inner hrep.1 hrep'.1)
    ((hi1.add hi2).add hi3) (local_cross hh hs ht hst)
  erw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul] at hbound
  rw [hz.deriv, hz'.deriv, real_inner_smul_left, real_inner_smul_right,
    Y.represents_inner_eq hrep hrep']
  linarith only [hu',hv',he',hbound]

end LiVariance
