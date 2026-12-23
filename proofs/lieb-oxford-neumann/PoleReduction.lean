module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import PoleClip
public import PolePenalty
public import PoleLimit
public import PoleDiameter
public import MeridianForce

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f g : V → ℝ}

local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)
variable {e : V} {δ r t : ℝ}

/-- A trial curve through the minimal score. For small positive shifts
each cost is bounded below by an admissible score. -/
def poleVariation (K : Set X) (n : ℕ) (x : X) (d : ℝ) : Prop :=
  ∃ j : ℝ → ℝ, j 0 = poleScore n x ∧ HasDerivAt j d 0 ∧
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∃ y ∈ K, poleScore n y ≤ j τ

/-- Analytic input for one pair of small conductors. The coordinates of
K are the two center radii, an energy budget, and a penalty budget.
These hypotheses are proved analytically in the paper. In particular
the weak compactness and elliptic regularity steps are not proved here.
Neither the signs of the tractions nor the optimal radii are assumed. -/
structure PoleProblem (b B s δ r t : ℝ) (e : V) where
  /-- Compact feasible set of pole distances, energy and penalty values. -/
  K : Set X
  compact : IsCompact K
  bounds : ∀ x ∈ K, x.1.1 ∈ Icc r b ∧ x.1.2 ∈ Icc t b ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2
  trial : ∀ g : V → ℝ, polePlates s δ (r • e) ((-t) • e) g →
    ∃ a ≤ dirichlet B g, ((r,t),a,0) ∈ K
  recover : ∀ x ∈ K, x.2.2 = 0 → ∃ g, polePlates s δ (x.1.1 • e) ((-x.1.2) • e) g ∧
    dirichlet B g ≤ x.2.1
  variation : ∀ n : ℕ, ∀ x ∈ K, IsMinOn (poleScore n) K x →
    ∃ D : MeridianData B x.1.1 x.1.2 δ, D.integrable x.1.1 ∧ D.integrable (-x.1.2) ∧
      (x.1.1 < b → poleVariation K n x (3 * D.traction x.1.1)) ∧
      (x.1.2 < b → poleVariation K n x (-3 * D.traction (-x.1.2)))

/-- Existence of a pole problem for every admissible thickening and placement. -/
def poleHypotheses (b B s : ℝ) (e : V) : Prop :=
  ∀ δ r t : ℝ, 0 < δ → 2*δ < s → b+δ < B →
    0 ≤ r → r ≤ b → 0 ≤ t → t ≤ b → s ≤ r+t → Nonempty (PoleProblem b B s δ r t e)

theorem pole_no_descent {K : Set X} {n : ℕ} {x : X} {d : ℝ}
    (hm : IsMinOn (poleScore n) K x) (hd : d < 0) (hv : poleVariation K n x d) : False := by
  obtain ⟨j,h0,hj,hv'⟩ := hv
  apply outward_blocked hj hd
  filter_upwards [hv'] with τ hτ
  obtain ⟨y,hy,hle⟩ := hτ
  rw [h0]
  exact (isMinOn_iff.mp hm y hy).trans hle

/-- Each moving plate must reach the outer endpoint in the penalized problem. -/
theorem pole_centers (P : PoleProblem b B s δ r t e) (n : ℕ) (x : X) (hx : x ∈ P.K)
    (hm : IsMinOn (poleScore n) P.K x) : x.1 = (b,b) := by
  obtain ⟨hr,ht,_⟩ := P.bounds x hx
  obtain ⟨D,hi,hj,hp,hm'⟩ := P.variation n x hx hm
  apply Prod.ext
  · exact hr.2.antisymm (le_of_not_gt fun h =>
      pole_no_descent hm (mul_neg_of_pos_of_neg (by norm_num) (D.upper_force hi)) (hp h))
  · exact ht.2.antisymm (le_of_not_gt fun h =>
      pole_no_descent hm (mul_neg_of_neg_of_pos (by norm_num) (D.lower_force hj)) (hm' h))

theorem move_plates (P : PoleProblem b B s δ r t e)
    (hf : polePlates s δ (r • e) ((-t) • e) f) :
    ∃ g, polePlates s δ (b • e) ((-b) • e) g ∧ dirichlet B g ≤ dirichlet B f := by
  obtain ⟨a,ha,hk⟩ := P.trial f hf
  obtain ⟨x,hx,hc,hle,hz⟩ := penalty_selection (A := dirichlet B f) P.compact
    (fun x hx => (P.bounds x hx).2.2) ⟨_,hk,ha,rfl⟩ (pole_centers P)
  obtain ⟨g,hg,hE⟩ := P.recover x hx hz
  rw [hc] at hg
  exact ⟨g,hg,hE.trans hle⟩

/-- Reduction for all positive gaps, conditional only on the indicated
condenser input. The input is unnecessary for the diameter theorem. -/
theorem antipodal_reduction (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (he : ‖e‖ = 1)
    (H : poleHypotheses b B s e)
    (hf : LipschitzWith 1 f) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B f := by
  apply pole_limit
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min ε (min (s/2) (B-b)) from
    lt_min hε (lt_min (by positivity) (by linarith)))
  rw [lt_min_iff,lt_min_iff] at hδ'
  have hδs : 2*δ < s := by linarith [hδ'.2.1]
  obtain ⟨u,r,t,hr,hr',ht,ht',hrt,hu,hE⟩ :=
    angular_plates (hb.trans hbB) hs he hf hv hw hd hδs.le
  obtain ⟨P⟩ := H δ r t hδ hδs (by linarith [hδ'.2.2]) hr hr' ht ht' hrt
  obtain ⟨g,⟨hg,hg',hv',hw'⟩,hgE⟩ := move_plates P hu
  refine ⟨g,hg,fun x => ⟨hδ.le.trans (hg' x).1, (hg' x).2.trans (by linarith)⟩,?_,?_,
    (hgE.trans hE).trans (le_add_of_nonneg_right hε.le)⟩
  · rw [hv' _ (mem_closedBall_self hδ.le),sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hδ]
    exact hδ'.1.le
  · rw [hw' _ (mem_closedBall_self hδ.le),abs_of_pos hδ]
    exact hδ'.1.le

end Neumann
