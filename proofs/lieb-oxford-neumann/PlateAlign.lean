module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import MeridianTransport

@[expose] public section

/-!
# Realigning nearby competitors

Both cutoff functions are centered at the target radii. A whole
neighborhood of each plate moves by the prescribed displacement. The
first deformation fixes the other plate even at its original location.
-/

open Metric Set
open scoped NNReal
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B r t δ s c σ τ a d : ℝ} {e : V} {f : V → ℝ}
namespace MeridianData
variable (D : MeridianData B r t δ)

private theorem align_one (he : ‖e‖ = 1) (hs : |σ| = 1) (ht : |τ| ≤ D.width / 2)
    (hc : c - τ * σ = a) {v : ℝ} (hf : ∀ z ∈ closedBall (a • e) δ, f z = v) :
    ∀ z ∈ closedBall (c • e) δ, D.moved e c σ τ f z = v := by
  intro z hz
  let y := z - (τ*σ) • e
  have hy : y ∈ closedBall (a • e) δ := by
    rw [mem_closedBall,dist_eq_norm,← hc,show y - (c-τ*σ) • e = z - c • e by unfold y; module]
    rwa [mem_closedBall,dist_eq_norm] at hz
  have hdist : dist y (c • e) ≤ δ + D.width := by
    have hi : dist y z = |τ| := by
      rw [dist_eq_norm,show y-z = -((τ*σ) • e) by unfold y; abel,norm_neg,norm_smul,
        he,mul_one,Real.norm_eq_abs,abs_mul,hs,mul_one]
    linarith [dist_triangle y z (c • e),mem_closedBall.mp hz,D.width_pos]
  have htr : D.transport e c σ τ y = z := by
    rw [transport,slide,D.cutoff_inner hdist,mul_one]
    exact sub_add_cancel ..
  have hi := Function.leftInverse_invFun (D.transport_bijective he hs ht c).1
  unfold moved
  rw [Function.comp_apply,← htr,hi]
  exact hf y hy

private theorem align_other (he : ‖e‖ = 1) (ha : |r-a| ≤ D.width/2)
    (hd : |t-d| ≤ D.width/2) (hm : ∀ z ∈ closedBall ((-d) • e) δ, f z = δ) :
    ∀ z ∈ closedBall ((-d) • e) δ, D.moved e r 1 (r-a) f z = δ := by
  intro z hz
  have hsep : 3*D.width ≤ r+t-2*δ := by
    unfold width
    linarith only [min_le_right (min (B-r-δ) (B-t-δ)) (r+t-2*δ)]
  have hl := dist_triangle (r • e) z ((-d) • e)
  rw [dist_eq_norm,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,
    dist_comm (r • e),sub_neg_eq_add] at hl
  have hg : δ + 2 * D.width ≤ dist z (r • e) := by
    linarith [D.width_pos,mem_closedBall.mp hz,(abs_le.mp hd).2,le_abs_self (r+d)]
  have htr := D.transport_fixed e 1 (r-a) hg
  have hi := Function.leftInverse_invFun (D.transport_bijective he abs_one ha r).1 z
  rw [htr] at hi
  unfold moved
  rw [Function.comp_apply,hi]
  exact hm z hz

theorem align (he : ‖e‖ = 1) {a d : ℝ} (ha : |r-a| ≤ D.width/2) (hd : |t-d| ≤ D.width/2)
    {L : ℝ≥0} {f : V → ℝ} (hf : LipschitzWith L f) (hv : ∀ z, f z ∈ Icc δ (s-δ))
    (hp : ∀ z ∈ closedBall (a • e) δ, f z = s-δ)
    (hm : ∀ z ∈ closedBall ((-d) • e) δ, f z = δ) :
    let u := D.moved e r 1 (r-a) f
    let g := D.moved e (-t) (-1) (t-d) u
    LipschitzWith (L*2) u ∧ LipschitzWith (L*2*2) g ∧
    (∀ z, g z ∈ Icc δ (s-δ)) ∧ (∀ z ∈ closedBall (r • e) δ, g z = s-δ) ∧
    (∀ z ∈ closedBall ((-t) • e) δ, g z = δ) := by
  have hs : |(-1:ℝ)| = 1 := by norm_num
  have hu : LipschitzWith (L*2) (D.moved e r 1 (r-a) f) :=
    hf.comp (D.transport_inv_lip he abs_one ha r)
  have hu₁ := D.align_one (c := r) he abs_one ha (by ring : r - (r-a)*1 = a) hp
  have hu₂ := D.align_other he ha hd hm
  refine ⟨hu,hu.comp (D.transport_inv_lip he hs hd (-t)),fun _ => hv _,
    D.moved_other he hs hd ?_ hu₁,D.align_one he hs hd ?_ hu₂⟩
  · rw [sub_neg_eq_add,abs_of_nonneg (add_nonneg D.hr D.ht)]
  · ring

end MeridianData
end Neumann
