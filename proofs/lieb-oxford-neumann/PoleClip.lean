module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Polarize
public import PoleRigid

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

variable {e : V} {δ : ℝ}

/-- The conductor values on two small closed balls. -/
def polePlates (s δ : ℝ) (v w : V) (g : V → ℝ) : Prop :=
  LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc δ (s-δ)) ∧
    (∀ x ∈ closedBall v δ, g x = s-δ) ∧ (∀ x ∈ closedBall w δ, g x = δ)

/-- Shifting by the lower value before clipping also works after an
overshoot from polarization. -/
theorem pole_clip (B : ℝ) (hf : LipschitzWith 1 f) (hd : s ≤ f v - f w)
    (hδ : 2*δ ≤ s) :
    ∃ g, polePlates s δ v w g ∧ dirichlet B g ≤ dirichlet B f := by
  let φ : ℝ → ℝ := fun x => max δ (min (s-δ) (x-f w))
  have hφ : LipschitzWith 1 φ := by
    have H : LipschitzWith 1 (fun x : ℝ => x-f w) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp
    have hc (z : ℝ) : LipschitzWith 1 (fun _ : ℝ => z) :=
      LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]
    simpa only [max_self] using (hc δ).max ((hc (s-δ)).min H)
  refine ⟨φ ∘ f, ⟨by simpa using hφ.comp hf,?_,?_,?_⟩,range_contraction B hf hφ⟩
  · exact fun x => ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  · intro x hx
    have hx' : |f x - f v| ≤ dist x v := by simpa [Real.dist_eq] using hf.dist_le_mul x v
    simp only [Function.comp_apply,φ,min_eq_left (show s-δ ≤ f x-f w by
      linarith [(abs_le.mp hx').1,mem_closedBall.mp hx]),max_eq_right (show δ ≤ s-δ by linarith)]
  · intro x hx
    have hx' : |f x - f w| ≤ dist x w := by simpa [Real.dist_eq] using hf.dist_le_mul x w
    exact max_eq_left ((min_le_right ..).trans ((abs_le.mp hx').2.trans (mem_closedBall.mp hx)))

theorem angular_plates (hB : 0 < B) (hs : 0 < s) (he : ‖e‖ = 1)
    (hf : LipschitzWith 1 f) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (hd : f v - f w = s) (hδ : 2*δ ≤ s) :
    ∃ (g : V → ℝ) (r t : ℝ), 0 ≤ r ∧ r ≤ b ∧ 0 ≤ t ∧ t ≤ b ∧ s ≤ r+t ∧
      polePlates s δ (r • e) ((-t) • e) g ∧ dirichlet B g ≤ dirichlet B f := by
  obtain ⟨u,r,t,hu,hr,hr',ht,ht',hst,hg,huE⟩ := angular_reduction hB hs he hf hv hw hd
  obtain ⟨g,hg',he'⟩ := pole_clip B hu hg hδ
  exact ⟨g,r,t,hr,hr',ht,ht',hst,hg',he'.trans huE⟩

end Neumann
