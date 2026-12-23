-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedDipoleBound

@[expose] public section

/-! # Integrating ball inequalities against radial weights -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b : ℝ} {e : Space n}

private theorem Shells.flat (hb : b < B) (hR : ∀ i, b ≤ S.R i) {x : Space n}
    (hx : ‖x‖ ≤ b) : (S.domain B n).w x = 1 := by
  change (ball (0 : Space n) B).indicator S.weight x = 1
  rw [indicator_of_mem (mem_ball_zero_iff.mpr (hx.trans_lt hb)), weight, V]
  have hz (i : ι) : shell (S.R i) (S.a i) x = 0 := by
    simp [shell, max_eq_left (sub_nonpos.mpr (hx.trans (hR i)))]
  simp [hz]

private theorem Shells.layer_ball (he : ‖e‖ = 1) (hp : 0 < b) (hb : b < B)
    (hR : ∀ i, b ≤ S.R i) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ R ∈ Icc b B, {x | t ≤ (S.domain B n).w x} =ᵐ[volume] ball (0 : Space n) R := by
  let D := S.domain B n
  let A := {x | t ≤ D.w x}
  let E := (fun x : Space n => ‖x‖) '' A
  have hbound : B ∈ upperBounds E := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra! h
    exact ht.1.not_ge ((show t ≤ D.w x from hx).trans (D.off x h.le).le)
  have hm : b ∈ E := by
    have hv : ‖b • e‖ = b := by rw [norm_smul_of_nonneg hp.le, he, mul_one]
    exact ⟨b • e, ht.2.trans (S.flat hb hR hv.le).ge, hv⟩
  have hi := le_csSup (show BddAbove E from ⟨B, hbound⟩) hm
  refine ⟨sSup E, ⟨hi, csSup_le ⟨_, hm⟩ hbound⟩, ?_⟩
  have hs : ∀ᵐ x : Space n, x ∉ sphere (0 : Space n) (sSup E) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      volume.addHaar_sphere_of_ne_zero (0 : Space n) (hp.trans_le hi).ne'
  filter_upwards [hs] with x hx
  rw [mem_sphere_zero_iff_norm] at hx
  change x ∈ A ↔ x ∈ ball (0 : Space n) (sSup E)
  rw [mem_ball_zero_iff]
  refine ⟨fun h => lt_of_le_of_ne (le_csSup ⟨_, hbound⟩ ⟨x, h, rfl⟩) hx, fun h => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := exists_lt_of_lt_csSup (show Set.Nonempty E from ⟨_, hm⟩) h
  exact (show t ≤ D.w y from hy).trans (D.anti _ _ hxy.le)

/-- A common bound on integrals over all relevant balls also holds with
the shell density. Integrands may change sign. -/
theorem Shells.weighted_from_balls (he : ‖e‖ = 1) (hp : 0 < b) (hb : b < B)
    (hR : ∀ i, b ≤ S.R i) {f : Space n → ℝ} {C : ℝ}
    (hf : IntegrableOn f (ball 0 B))
    (h : ∀ R ∈ Icc b B, (∫ x in ball 0 R, f x) ≤ C) :
    (∫ x, (S.domain B n).w x * f x) ≤ C := by
  let D := S.domain B n
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g := (ball (0 : Space n) B).indicator f
  let F := fun x t => (Ioc (0 : ℝ) (D.w x)).indicator (fun _ => g x) t
  have hw : Measurable D.w := S.cont_weight.measurable.indicator measurableSet_ball
  have hg : Integrable g := hf.integrable_indicator measurableSet_ball
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hm : MeasurableSet {p : Space n × ℝ | p.2 ∈ Ioc 0 (D.w p.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hw.comp measurable_fst))
    exact (hg.comp_fst ν).indicator hm
  have hv (x : Space n) : ∫ t, F x t ∂ν = D.w x * f x := by
    unfold ν F
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc le_rfl (S.le_one B x)), setIntegral_const,
      Real.volume_real_Ioc, sub_zero, max_eq_left (D.nn x), smul_eq_mul]
    rcases lt_or_ge ‖x‖ B with h' | h'
    · rw [show g x = f x from indicator_of_mem (mem_ball_zero_iff.mpr h') f]
    rw [D.off x h', zero_mul, zero_mul]
  change (∫ x, D.w x * f x) ≤ C
  simp_rw [← hv]
  rw [integral_integral_swap hi]
  have hc : ∫ _ : ℝ, C ∂ν = C := by
    simp [ν, Real.volume_real_Ioc]
  refine le_trans ?_ hc.le
  apply integral_mono_ae hi.integral_prod_right (integrable_const C)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  obtain ⟨R, hmem, hA⟩ := S.layer_ball he hp hb hR ht
  refine le_trans (le_of_eq ?_) (h R hmem)
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae ?_
  filter_upwards [hA] with x hx
  have hiff : t ∈ Ioc 0 (D.w x) ↔ x ∈ ball (0 : Space n) R :=
    (and_iff_right ht.1).trans hx
  by_cases hx' : x ∈ ball (0 : Space n) R
  · exact (indicator_of_mem (hiff.mpr hx') (fun _ => g x)).trans
      ((indicator_of_mem (ball_subset_ball hmem.2 hx') f).trans (indicator_of_mem hx' f).symm)
  exact (indicator_of_notMem (mt hiff.mp hx') (fun _ => g x)).trans (indicator_of_notMem hx' f).symm

end Weighted
