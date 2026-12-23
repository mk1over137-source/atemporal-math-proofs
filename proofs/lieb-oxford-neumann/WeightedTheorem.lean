-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedValue
public import WeightedUnique

@[expose] public section

/-! # The weighted two-obstacle theorem -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

open scoped ENNReal

variable {P : Profiles} {D : Domain n} {p q e : Space n} {b r t : ℝ}
variable {ι : Type} [Fintype ι] (S : Shells ι) {B : ℝ}

theorem Selected.realize (hs : Selected P D b) (hw : ∀ x, D.w x ≤ 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (h : M P D p q ≠ ⊤) :
    ∃ u, P.Good u ∧ Aligned b p q u ∧ Minimizes P D p q u (fderiv ℝ u) := by
  obtain ⟨v,G,hG,hv⟩ := finite_iff.mp h
  obtain ⟨u,hu,ho,hf,hm⟩ := hs.attain hp hq hv (hG.upper hw)
  have hU := h1_lipschitz D hu.1
  have hF : Feasible P D p q u := .of_forall hf
  refine ⟨u,hu,ho,hU,hF,le_antisymm ?_ (le_trial hU hF)⟩
  refine le_iInf fun f => le_iInf fun F => le_iInf fun hf' => le_iInf fun hF' => ?_
  exact ENNReal.ofReal_le_ofReal (hm f _ hF' (hf'.upper hw))

theorem Selected.mod_constants (hs : Selected P D b) (hw : ∀ x, D.w x ≤ 1)
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) {u v : Space n → ℝ}
    {G H : Space n → Space n →L[ℝ] ℝ}
    (hu : Minimizes P D p q u G) (hv : Minimizes P D p q v H) :
    ∃ c : ℝ, ∀ᵐ x, ‖x‖ < D.B → u x - v x = c := by
  have hn (F : Space n → Space n →L[ℝ] ℝ) : 0 ≤ ∫ x, D.w x * ‖F x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (D.nn x) (sq_nonneg _)
  have hE := congrArg ENNReal.toReal (hv.2.2.trans hu.2.2.symm)
  rw [ENNReal.toReal_ofReal (hn H), ENNReal.toReal_ofReal (hn G)] at hE
  have hV := hv.1.upper hw
  rw [hE] at hV
  apply hs.unique hp hq hu.2.1 hv.2.1 (hu.1.upper hw) hV
  intro J g hg hf
  exact (ENNReal.ofReal_le_ofReal_iff (hn (fderiv ℝ g))).mp
    (hu.2.2.le.trans (le_trial (h1_lipschitz D hg) hf))

/-- Theorem 1. Both comparisons of extended-real minima, attainment with a common
Lipschitz bound and displaced-sphere order, and uniqueness up to constants.
The graph definition of H¹ is in WeightedSobolev. -/
theorem Shells.obstacle (P : Profiles) (hB : 0 < B) (hb : b ≤ B)
    (hR : ∀ i, b ≤ S.R i) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ t)
    (hr : r ≤ b) (ht : t ≤ b) :
    let D := S.domain B n
    M P D (r • e) ((-t) • e) ≤ M P D (‖p‖ • e) ((-‖q‖) • e) ∧
    M P D (‖p‖ • e) ((-‖q‖) • e) ≤ M P D p q ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b → M P D x y ≠ ⊤ →
      ∃ u, P.Good u ∧ Aligned b x y u ∧ Minimizes P D x y u (fderiv ℝ u)) ∧
    (∀ x y : Space n, ‖x‖ ≤ b → ‖y‖ ≤ b →
      ∀ u v G H, Minimizes P D x y u G → Minimizes P D x y v H →
        ∃ c : ℝ, ∀ᵐ z, ‖z‖ < B → u z - v z = c) := by
  let hs := S.selected (n := n) P hB hb hR
  have hw := S.le_one (n := n) B
  refine ⟨hs.move hw he ?_ ?_ hr ht, hs.move hw he le_rfl le_rfl
    (hp.trans hr) (hq.trans ht), ?_, ?_⟩
  · simpa [norm_smul, he] using hp
  · simpa [norm_smul, he] using hq
  · exact fun _ _ hx hy => hs.realize hw hx hy
  · exact fun _ _ hx hy _ _ _ _ => hs.mod_constants hw hx hy

end Weighted
