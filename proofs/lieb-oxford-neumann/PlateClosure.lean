module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import BallSmooth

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

/-- Box of center distances and bounded energy and penalty coordinates. -/
def plateBox (b B r t : ℝ) : Set X :=
  (Icc r b ×ˢ Icc t b) ×ˢ (Icc 0 (B^3+1) ×ˢ Icc 0 (B^3+1))

/-- No common Lipschitz constant is imposed before taking closure. -/
def plateTrials (P : FlatPenalty) (b B s δ r t : ℝ) (e : V) : Set X :=
  {y | y ∈ plateBox b B r t ∧ ∃ (L : ℝ≥0) (u : V → ℝ), LipschitzWith L u ∧
    (∀ z, u z ∈ Icc δ (s-δ)) ∧
    (∀ z ∈ closedBall (y.1.1 • e) δ, u z = s-δ) ∧
    (∀ z ∈ closedBall ((-y.1.2) • e) δ, u z = δ) ∧
    dirichlet B u ≤ y.2.1 ∧ P.cost B u ≤ y.2.2}

/-- Closure of the set of plate trial data. -/
def plateSet (P : FlatPenalty) (b B s δ r t : ℝ) (e : V) : Set X :=
  closure (plateTrials P b B s δ r t e)

theorem plateBox_compact (b B r t : ℝ) : IsCompact (plateBox b B r t) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

theorem plateSet_compact (P : FlatPenalty) (b B s δ r t : ℝ) (e : V) :
    IsCompact (plateSet P b B s δ r t e) :=
  (plateBox_compact b B r t).closure_of_subset (fun _ hy => hy.1)

theorem plateSet_box (hx : x ∈ plateSet P b B s δ r t e) :
    x ∈ plateBox b B r t :=
  closure_minimal (show plateTrials P b B s δ r t e ⊆ plateBox b B r t from fun _ hy => hy.1)
    (plateBox_compact b B r t).isClosed hx

theorem plate_cost_zero (P : FlatPenalty) (B : ℝ) (hf : LipschitzWith 1 f) : P.cost B f = 0 := by
  have hz (u : V) : P.p ‖fderiv ℝ f u‖ = 0 :=
    P.flat _ (by simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := u) hf)
  simp [FlatPenalty.cost,hz]

theorem plateSet_trial (P : FlatPenalty) (hB : 0 ≤ B) (hr : r ≤ b) (ht : t ≤ b)
    (hf : polePlates s δ (r • e) ((-t) • e) f) :
    ((r,t),dirichlet B f,0) ∈ plateSet P b B s δ r t e := by
  refine subset_closure (show ((r,t),dirichlet B f,0) ∈ plateTrials P b B s δ r t e from
    ⟨?_,1,f,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,le_rfl,(plate_cost_zero P B hf.1).le⟩)
  have hz : dirichlet 0 f = 0 := by simp [dirichlet]
  have hi := shell_energy hf.1 (le_refl 0) hB
  rw [hz,zero_pow (by decide : 3 ≠ 0),sub_zero,zero_add] at hi
  exact ⟨⟨⟨le_rfl,hr⟩,⟨le_rfl,ht⟩⟩,⟨dirichlet_nonneg B f,by linarith⟩,le_rfl,by positivity⟩

end Neumann
