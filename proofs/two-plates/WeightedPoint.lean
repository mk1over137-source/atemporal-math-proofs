-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
module

public import WeightedPlate

@[expose] public section

/-! # Prescribed differences and extremal diameter endpoints -/

noncomputable section
namespace Weighted

open Set MeasureTheory Metric Filter
open scoped Topology InnerProductSpace NNReal

variable {n : ℕ}

variable {ι : Type} [Fintype ι] (S : Shells ι)
  {D : Domain n} {B b s : ℝ} {p q e : Space n} {f : Space n → ℝ}

private theorem point_trial (hf : LipschitzOnWith 1 f (closedBall 0 D.B))
    (h : f p - f q = s) :
    plateValue D 0 0 s p q ≤ ENNReal.ofReal (energy D.w f) := by
  let u := fun x => f x - f q
  have hu : PlateAdmissible D.B 0 0 s p q u := by
    refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
    · intro x hx y hy
      dsimp [u]
      rw [dist_sub_right]
      exact hf.dist_le_mul x hx y hy
    · intro x _ hx
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hx)]
      exact h
    · intro x _ hx
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hx)]
      exact sub_self _
  have he : energy D.w u = energy D.w f := by simp only [u, energy, fderiv_sub_const]
  exact (plate_le_trial (D := D) hu).trans_eq (congrArg ENNReal.ofReal he)

private theorem point_comparison (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hs : 0 < s) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (h : f p - f q = s) :
    plateValue (S.domain B n) 0 0 s (b • e) ((-b) • e) ≤
      ENNReal.ofReal (energy (S.domain B n).w f) := by
  obtain ⟨h₁, h₂, _⟩ := S.plates hB hb hR le_rfl le_rfl hs he hp hq le_rfl le_rfl
  exact (h₁.trans h₂).trans (point_trial (D := S.domain B n) hf h)

/-- Corollary 7, including the sharp endpoint. One function on the chosen diameter
minimizes the energy simultaneously against all admissible centers and functions. -/
theorem Shells.diameter_minimum (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) :
    ∃ g : Space n → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧
      ∀ p q : Space n, ‖p‖ ≤ b → ‖q‖ ≤ b → ∀ f : Space n → ℝ,
        LipschitzOnWith 1 f (closedBall 0 B) → f p - f q = s →
          energy (S.domain B n).w g ≤ energy (S.domain B n).w f := by
  have h0 : 0 ≤ b := by linarith
  have hp : ‖b • e‖ ≤ b := by simp [norm_smul, he, abs_of_nonneg h0]
  have hq : ‖(-b) • e‖ ≤ b := by simp [norm_smul, he, abs_of_nonneg h0]
  have hsep : 0 + 0 + s ≤ ‖b • e - (-b) • e‖ := by
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ b - -b)]
    linarith
  have hfin := (plate_finite_iff (D := S.domain B n) le_rfl le_rfl hs
    (hp.trans hb) (hq.trans hb)).mpr hsep
  obtain ⟨g, hl, hg, _, ha, hv, _⟩ :=
    S.plate_realize hB hb hR le_rfl le_rfl hs hp hq hfin
  refine ⟨g, hl, hg, ha.2.1 _ (mem_closedBall_zero_iff.mpr (hp.trans hb)) (by simp),
    ha.2.2 _ (mem_closedBall_zero_iff.mpr (hq.trans hb)) (by simp), ?_⟩
  intro x y hx hy f hf h
  have hn : 0 ≤ energy (S.domain B n).w f :=
    integral_nonneg fun z => mul_nonneg ((S.domain B n).nn z) (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp
    (hv.trans_le (point_comparison S hB hb hR hs he hx hy hf h))

/-- Move an arbitrary prescribed difference to the ends of any chosen diameter. -/
theorem Shells.points (hB : 0 < B) (hb : b ≤ B) (hR : ∀ i, b ≤ S.R i)
    (hs : 0 < s) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b)
    (hf : LipschitzOnWith 1 f (closedBall 0 B)) (h : f p - f q = s) :
    ∃ g : Space n → ℝ, LipschitzWith 1 g ∧ (∀ z, g z ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ energy (S.domain B n).w g ≤ energy (S.domain B n).w f := by
  have hd := hf.dist_le_mul p (mem_closedBall_zero_iff.mpr (hp.trans hb)) q
    (mem_closedBall_zero_iff.mpr (hq.trans hb))
  rw [Real.dist_eq, h, abs_of_pos hs, dist_eq_norm, NNReal.coe_one, one_mul] at hd
  have hsb : s ≤ 2 * b := by linarith [norm_sub_le p q]
  obtain ⟨g, hl, hg, h₁, h₂, hm⟩ := S.diameter_minimum hB hb hR hs hsb he
  exact ⟨g, hl, hg, h₁, h₂, hm p q hp hq f hf h⟩

end Weighted
