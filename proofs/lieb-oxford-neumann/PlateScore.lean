module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PlateRecovery
public import PlatePenalty
public import MeridianWork

@[expose] public section

open scoped NNReal
open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)
variable {e : V} {δ r t : ℝ} {P : FlatPenalty} {x : X}

/-- A comparison at the starting radii bounds every minimum strictly
below the cutoff on either coordinate. -/
theorem plateSet_min_le (hB : 0 ≤ B) (hs : 2*δ ≤ s) (hr : r ≤ b) (ht : t ≤ b)
    (hst : s ≤ r+t) (he : ‖e‖ = 1) {n : ℕ}
    (hm : IsMinOn (poleScore n) (plateSet P b B s δ r t e) x) :
    poleScore n x ≤ B^3 := by
  let w := (-t) • e
  have hl : LipschitzWith 1 (fun z => dist z w) :=
    LipschitzWith.of_dist_le_mul fun z y => by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le z y w
  have hd : s ≤ dist (r • e) w - dist w w := by
    rw [dist_self,sub_zero,dist_eq_norm,show r • e - w = (r+t) • e by unfold w; module,
      norm_smul,he,mul_one,Real.norm_eq_abs]
    exact hst.trans (le_abs_self _)
  obtain ⟨u,hu,_⟩ := pole_clip (v := r • e) (w := w) B hl hd hs
  have hi := isMinOn_iff.mp hm _ (plateSet_trial P hB hr ht hu)
  have h0 : dirichlet 0 u = 0 := by simp [dirichlet]
  have hc := shell_energy hu.1 (le_refl 0) hB
  rw [h0,zero_pow (by decide : 3 ≠ 0),sub_zero,zero_add] at hc
  exact hi.trans (by simpa [poleScore] using hc)

theorem plate_cost_nonneg (P : FlatPenalty) (B : ℝ) (f : V → ℝ) : 0 ≤ P.cost B f :=
  integral_nonneg fun _ => P.nonneg _

/-- Dirichlet energy plus the scaled penalty for violating the slope constraint. -/
def plateScore (n : ℕ) (B : ℝ) (f : V → ℝ) : ℝ :=
  dirichlet B f + (n+1:ℝ) * platePenalty.cost B f

/-- Convert a genuine competitor to a pair of budgets in the closure. -/
theorem plateSet_of_score {a d : ℝ} {L : ℝ≥0} {n : ℕ} (ha : a ∈ Icc r b) (hd : d ∈ Icc t b)
    (hf : LipschitzWith L f) (hv : ∀ z, f z ∈ Icc δ (s-δ))
    (hp : ∀ z ∈ closedBall (a • e) δ, f z = s-δ)
    (hm : ∀ z ∈ closedBall ((-d) • e) δ, f z = δ)
    (hi : plateScore n B f ≤ B^3+1) :
    ((a,d),dirichlet B f,platePenalty.cost B f) ∈ plateSet platePenalty b B s δ r t e := by
  have hE := dirichlet_nonneg B f
  have hH := plate_cost_nonneg platePenalty B f
  have hh := mul_le_mul_of_nonneg_right (by simp : (1:ℝ) ≤ (n:ℝ)+1) hH
  unfold plateScore at hi
  apply subset_closure
  exact ⟨⟨⟨ha,hd⟩,⟨hE,by linarith⟩,hH,by linarith⟩,L,f,hf,hv,hp,hm,le_rfl,le_rfl⟩

end Neumann
