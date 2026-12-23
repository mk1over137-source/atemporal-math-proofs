-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedGreen
public import WeightedProxyBase
public import WeightedStrict

@[expose] public section

/-! # The weighted dipole estimate and strict high plate motion -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {P : Profiles} {D : Domain n} {l r t δ : ℝ}
  {p q e : Space n} {u : Space n → ℝ}

/-- The weak equation admits the regularized dipole as a test. -/
theorem NeumannEquation.test_dipole (h : NeumannEquation D P l p q u)
    (hδ : 0 < δ) (e : Space n) :
    moment D P l δ p q e u =
      ∫ x, D.w x * pairGrad (fderiv ℝ u x) (fderiv ℝ (dipole δ p e) x) := by
  obtain ⟨K, g, hg, hv, hd⟩ := dipole_extension hδ p e D.B
  refine Eq.trans ?_ ((h g _ (h1_lipschitz D hg).weak.2).symm.trans ?_)
  · unfold moment
    apply congrArg (l * ·)
    apply integral_congr_ae
    filter_upwards with x
    rcases lt_or_ge ‖x‖ D.B with hx | hx
    · rw [hv (mem_closedBall_zero_iff.mpr hx.le)]
    simp only [D.off x hx, zero_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases lt_or_ge ‖x‖ D.B with hx | hx
  · rw [hd (mem_ball_zero_iff.mpr hx)]
  simp only [D.off x hx, zero_mul]

variable {ι : Type} [Fintype ι] (S : Shells ι) {B b a d α β s : ℝ}

/-- The core sphere must stay inside the flat region. The estimate is
uniform as the core radius decreases. -/
theorem Shells.uniform_dipole (hn : 1 ≤ n) (hp : 0 < b) (hb : b < B)
    (hR : ∀ i, b ≤ S.R i) : UniformDipoleBound (S.domain B n) b := by
  let A := (n : ℝ) * (volume : Measure (Space n)).toSphere.real univ
  have hB := hp.trans hb
  refine ⟨B + A, by unfold A; positivity, ?_⟩
  intro δ hδ hBδ P l r t η s e u he hr hm ht hu ho hN hη hh
  have hv (R : ℝ) (h : b ≤ R) :=
    dipole_ball_bound hn hr.1 ht hδ (hm.trans_le h) he ho hu.1 hη hh
  rw [hN.test_dipole hδ]
  have hl := S.weighted_from_balls he hp hb hR (hv B hb.le).1 (fun R h => (hv R h.1).2)
  apply hl.trans
  apply mul_le_mul_of_nonneg_right _ hη.le
  change 1 + A / δ ≤ (B + A) / δ
  rw [add_div]
  have hδ' : b + δ < B := hBδ
  exact add_le_add_left ((one_le_div hδ).mpr (by linarith only [hδ', hp])) _

/-- Strict outward motion of a positive-radius plate, including the sharp
feasibility threshold. The other plate may have radius zero. -/
theorem Shells.plate_strict_positive (hn : 1 ≤ n) (hb : b < B)
    (hR : ∀ i, b ≤ S.R i) (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 < s)
    (he : ‖e‖ = 1) (ht : t ∈ Icc 0 b) (ha : 0 ≤ a) (had : a < d) (hd : d < b)
    (hgap : α + β + s ≤ a + t) :
    plateValue (S.domain B n) α β s (d • e) ((-t) • e) <
      plateValue (S.domain B n) α β s (a • e) ((-t) • e) := by
  obtain ⟨C, hC, hu⟩ := S.uniform_dipole hn ((ha.trans_lt had).trans hd) hb hR
  refine S.plate_strict_first ?_ hb hR hα hβ hs he ht ha had hd hgap
  intro δ hδ hdb hδB
  refine ⟨C / δ, div_pos hC hδ, ?_⟩
  intro P l r t η s e u he hr
  exact hu δ hδ hδB he ⟨hr.1, hr.2.trans hd.le⟩
    ((add_le_add_left hr.2 δ).trans_lt hdb)

end Weighted
