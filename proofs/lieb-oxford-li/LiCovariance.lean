module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- After Yong Li, Hexagon 2612.02335v1, §2. Proofs assisted by OpenAI Codex.
public import LiCovKernel

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Gradient ENNReal
open LiebOxford LiebOxford.Blueprint LiebOxford.Blueprint.C0 LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0.Units (raw)
noncomputable section
namespace LiVariance

variable {h : R3 → ℝ} {cap decay s t : ℝ}

local notation "J" => Ioo (0:ℝ) 1
local notation "ρ" => chargeMeasure
local notation "π₂" => chargeMeasure.prod chargeMeasure
local notation "σ" => volume.restrict (Ioo (0:ℝ) 1)
local instance : IsProbabilityMeasure ρ := Z.l13Law.2.1

/-! Li §2, inequality (6). Evaluate the Hilbert variance by polarization.
Use compact-interval bounds for each pair and exchange only the nonnegative
costs. The sole integrability input beyond positivity and regularity is the
one-dimensional rate controlled by the separate layer theorem. -/

/-- For two independent charges the mean squared field difference equals twice the variance
of the field. -/
theorem pair_variance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {z : ℝ → H} (hi : Integrable z ρ)
    (hsq : Integrable (fun u => ‖z u‖^2) ρ) :
    Integrable (fun p : ℝ × ℝ => ‖z p.2-z p.1‖^2) π₂ ∧
    (∫ p : ℝ × ℝ, ‖z p.2-z p.1‖^2 ∂π₂) = 2*variance z := by
  have hp : Integrable (fun p : ℝ × ℝ => ‖z p.2-z p.1‖^2) π₂ := by
    have hmeas := ((hi.comp_snd ρ).sub (hi.comp_fst ρ)).norm.aestronglyMeasurable
    refine (((hsq.comp_snd ρ).add (hsq.comp_fst ρ)).const_mul 2).mono'
      (hmeas.pow 2) (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖z p.2‖-‖z p.1‖)])
  refine ⟨hp,?_⟩
  rw [integral_prod _ hp]
  let m := ∫ x, z x ∂ρ
  let e := ∫ x, ‖z x‖^2 ∂ρ
  have h' (u : ℝ) :
      (∫ v, ‖z v-z u‖^2 ∂ρ) = e+‖z u‖^2-2*inner ℝ m (z u) := by
    simp only [norm_sub_sq_real]
    simp_rw [real_inner_comm (z u)]
    erw [integral_add (hsq.sub ((hi.const_inner (𝕜:=ℝ) (z u)).const_mul (2:ℝ)))
      (integrable_const (‖z u‖^2)), integral_sub hsq ((hi.const_inner _).const_mul _),
      integral_const_mul, integral_inner hi]
    simp only [e,m,integral_const,probReal_univ,one_smul]
    ring
  simp_rw [h']
  erw [integral_sub ((integrable_const e).add hsq) ((hi.const_inner (𝕜:=ℝ) m).const_mul (2:ℝ)),
    integral_add (integrable_const _) hsq,integral_const_mul,integral_inner hi]
  simp only [variance,e,m,real_inner_self_eq_norm_sq,integral_const,probReal_univ,one_smul]
  ring

/-- Li’s inequality (6) bounds the variance by the integral of the covariance rate. -/
theorem covariance (hh : PositiveDensity h cap decay) (hm : 1 ≤ raw.mass h)
    (hR : IntegrableOn (rate h) (Ioo (0:ℝ) 1)) :
    9/4 * variance (raw.Z h) ≤ ∫ s in Ioo (0:ℝ) 1, rate h s := by
  obtain ⟨_,_,hi,h2,_⟩ := Z.l15_of l7 l9 hh
  obtain ⟨hp,he⟩ := pair_variance hi h2
  obtain ⟨hc,ht⟩ := pair_cost hh hm hR
  have hv := integral_mono_ae (hp.const_mul (9/8:ℝ)) (hc.add hc.swap) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae charges_ae,
      Measure.quasiMeasurePreserving_snd.ae charges_ae] with p hu hv
    exact pair_bound hh hm p hu hv)
  rw [integral_const_mul,he,integral_add' hc hc.swap] at hv
  have hs : (∫ p : ℝ × ℝ, (pairTotal h ∘ Prod.swap) p ∂π₂) =
      ∫ p : ℝ × ℝ, pairTotal h p ∂π₂ := integral_prod_swap (pairTotal h)
  rw [hs,ht] at hv
  linarith only [hv]

end LiVariance
