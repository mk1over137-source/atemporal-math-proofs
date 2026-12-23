module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import Antipodal
public import HeatDiagonal

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

variable {f : V → ℝ}

variable {e : V}

/-- Theorem 9, including the endpoint, without elliptic regularity assumptions. -/
theorem heat_antipodal (hb : 0 < b) (hbB : b < B) (hs : 0 < s)
    (he : ‖e‖ = 1)
    (hf : LipschitzOnWith 1 f (closedBall 0 B))
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (hd : f v - f w = s) :
    ∃ g : V → ℝ, LipschitzWith 1 g ∧ (∀ x, g x ∈ Icc 0 s) ∧
      g (b • e) = s ∧ g ((-b) • e) = 0 ∧ dirichlet B g ≤ dirichlet B f := by
  obtain ⟨F,hF,hfF,hE⟩ := extend_closed_pole hf
  rw [hfF (mem_closedBall_zero_iff.mpr (hv.trans hbB.le)),
    hfF (mem_closedBall_zero_iff.mpr (hw.trans hbB.le))] at hd
  rw [← hE]
  obtain ⟨u,r,t,hu,hr,hr',ht,ht',hst,hg,huE⟩ := angular_reduction (hb.trans hbB) hs he hF hv hw hd
  obtain ⟨z,⟨hl,hzr,hp,hq⟩,hzE⟩ := pole_clip (v := r • e) (w := (-t) • e) (s := s) (δ := 0)
    B hu hg (by linarith)
  rw [sub_zero] at hzr hp
  obtain ⟨g,hg,hb',hp',hq',hE'⟩ := heat_endpoints hb hbB hs he ⟨hr,hr'⟩ ⟨ht,ht'⟩ hst hl hzr
    (hp _ (mem_closedBall_self le_rfl)) (hq _ (mem_closedBall_self le_rfl))
  exact ⟨g,hg,hb',hp',hq',hE'.trans (hzE.trans huE)⟩

theorem heat_realizesMinimum (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) :
    realizesMinimum b B s (b • e) ((-b) • e) := by
  obtain ⟨f,v,w,hf,_,hv,hw,hd,hmin⟩ := gapMinimum_mem (hb.trans hbB) hs hsb
  obtain ⟨g,hg,_,hp,hq,hgE⟩ := heat_antipodal hb hbB hs he hf.lipschitzOnWith hv hw hd
  have hgap : g (b • e) - g ((-b) • e) = s := by rw [hp,hq,sub_zero]
  refine ⟨fun x => g x - g 0, LipschitzWith.of_dist_le_mul (fun x y => by
    simpa only [dist_sub_right] using hg.dist_le_mul x y), sub_self _,
    by rw [sub_sub_sub_cancel_right,hgap], ?_⟩
  rw [shift_energy]
  exact (hgE.trans_eq hmin.symm).antisymm (gapMinimum_le hs (pole_norm hb he).1.le
    (pole_norm hb he).2.le hg hgap.ge)

theorem heat_pinned_limit (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1)
    (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => s^3 / sInf (pinnedCosts (D n) (b • e) ((-b) • e) s))
      atTop (𝓝 (gapEnvelope b B s)) :=
  pinned_limit hb hbB hs hsb (pole_norm hb he).1.le (pole_norm hb he).2.le
    (heat_realizesMinimum hb hbB hs hsb he) D

theorem heat_pinned_bounds (hb : 0 < b) (hbB : b < B)
    (hs : 0 < s) (hsb : s ≤ 2 * b) (he : ‖e‖ = 1) {n : ℕ} (D : FiniteData b B n) :
    (pinnedCosts D (b • e) ((-b) • e) s).Nonempty ∧
    sInf (pinnedCosts D (b • e) ((-b) • e) s) - 12*B^3*step n ≤ gapMinimum b B s ∧
    gapMinimum b B s ≤ sInf (pinnedCosts D (b • e) ((-b) • e) s) +
      12*B^3*step n + 225*B^2*step n :=
  pinned_bounds (hb.trans hbB) hs (pole_norm hb he).1.le (pole_norm hb he).2.le
    (heat_realizesMinimum hb hbB hs hsb he) D

end Neumann
