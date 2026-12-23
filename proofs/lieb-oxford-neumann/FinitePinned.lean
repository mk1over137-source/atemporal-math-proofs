module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import NestedDefinitions
public import FiniteRate

@[expose] public section

open Metric Filter Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B b s : ℝ} {v w : V}

/- The geometric assertion that a given pair realizes the minimum
is an explicit hypothesis. The full finite-list theorem does not use it. -/
variable {n : ℕ}
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem pinned_congr (D : FiniteData b B n) {f g : V → ℝ}
    (h : EqOn f g (pinnedNodes D v w : Set V)) : D.evalCost f = D.evalCost g := by
  refine Finset.sum_congr rfl fun x hx => congrArg (D.mesh.weight x * ·) ?_
  have hm : x ∈ pinnedNodes D v w := by simp [pinnedNodes,hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : x + step n • e i ∈ pinnedNodes D v w :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩))))
  rw [h hm,h hs]

/-- The exact optimum has a global Lipschitz representative realizing
this particular ordered pair. -/
def realizesMinimum (b B s : ℝ) (v w : V) : Prop :=
  ∃ f : V → ℝ, LipschitzWith 1 f ∧ f 0 = 0 ∧ f v - f w = s ∧ dirichlet B f = gapMinimum b B s

theorem pinned_bounds (hB : 0 < B) (hs : 0 < s) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b)
    (H : realizesMinimum b B s v w) (D : FiniteData b B n) :
    (pinnedCosts D v w s).Nonempty ∧
    sInf (pinnedCosts D v w s) - 12*B^3*step n ≤ gapMinimum b B s ∧
    gapMinimum b B s ≤ sInf (pinnedCosts D v w s) + 12*B^3*step n + 225*B^2*step n := by
  obtain ⟨f,hf,hz,he,hE⟩ := H
  let a := fun x : ↥(pinnedNodes D v w) => f x
  have hr : EqOn (pinnedRead D v w a) f ↑(pinnedNodes D v w) := by
    intro x hx
    exact dite_eq_left (show x ∈ pinnedNodes D v w from hx)
  have h0 : (0:V) ∈ pinnedNodes D v w := by simp [pinnedNodes]
  have h1 : v ∈ pinnedNodes D v w := by simp [pinnedNodes]
  have h2 : w ∈ pinnedNodes D v w := by simp [pinnedNodes]
  have hmem : D.evalCost f ∈ pinnedCosts D v w s := by
    refine ⟨a,?_,(hr h0).trans hz, by rw [hr h1,hr h2,he],pinned_congr D hr⟩
    intro x hx y hy
    rw [hr hx,hr hy]
    exact hf x y
  have hn : (pinnedCosts D v w s).Nonempty := ⟨_,hmem⟩
  refine ⟨hn,?_,?_⟩
  · have hbd : BddBelow (pinnedCosts D v w s) := by
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,_,_,rfl⟩
      exact Finset.sum_nonneg fun x _ => mul_nonneg (D.mesh.weight_nonneg x) (pointCost_nonneg ..)
    linarith only [csInf_le hbd hmem, hE, (abs_le.mp (program_error D hB hf)).2,
      meshEnergy_le (B := B) hf.lipschitzOnWith n]
  · rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply le_csInf hn
    rintro _ ⟨p,hp,_,hd,rfl⟩
    obtain ⟨F,hF,hpF⟩ := hp.extend_real
    rw [hpF h1,hpF h2] at hd
    rw [pinned_congr D hpF]
    obtain ⟨g,hg,hgf,hgE⟩ := meshEnergy_recovery_nine hF n hB.le
    have hgap : g w + s ≤ g v + 6*step n := by
      linarith only [hd,(abs_le.mp (hgf v)).1,(abs_le.mp (hgf w)).2]
    have hl : s ≤ dist v w := by
      have h : |F v - F w| ≤ dist v w := by simpa [Real.dist_eq] using hF.dist_le_mul v w
      linarith only [hd,(abs_le.mp h).2]
    have hnew := gapMinimum_le (B := B) hs hv hw (max_cone_lip hg (g w+s) v)
      (by
        rw [dist_self, sub_zero, dist_comm w v,
          max_eq_left (show g w + s - dist v w ≤ g w by linarith)]
        exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact le_max_right _ _))
    have hh := step_pos n
    have hu := dirichlet_max_cone hB hg hgap (by positivity)
    linarith only [hnew,hu,hgE,(abs_le.mp (program_error D hB hF)).1]

theorem pinned_limit (hb : 0 < b) (hbB : b < B) (hs : 0 < s) (hsb : s ≤ 2*b)
    (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ b) (H : realizesMinimum b B s v w)
    (D : ∀ n, FiniteData b B n) :
    Tendsto (fun n => s^3 / sInf (pinnedCosts (D n) v w s))
      atTop (𝓝 (gapEnvelope b B s)) := by
  rw [(finite_gap_optimum hb hbB hs hsb D).2.1]
  refine tendsto_const_nhds.div ?_ (gapMinimum_pos hb hbB hs hsb).ne'
  have ht (C : ℝ) : Tendsto (fun n => gapMinimum b B s + C*step n) atTop
      (𝓝 (gapMinimum b B s)) := by simpa using (step_tendsto.const_mul C).const_add _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (-(12*B^3 + 225*B^2)))
    (ht (12*B^3)) ?_ ?_
  · intro n
    linarith only [(pinned_bounds (hb.trans hbB) hs hv hw H (D n)).2.2]
  · intro n
    linarith only [(pinned_bounds (hb.trans hbB) hs hv hw H (D n)).2.1]

end Neumann
