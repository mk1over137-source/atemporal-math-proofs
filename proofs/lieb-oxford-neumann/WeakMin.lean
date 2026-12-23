module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import WeakMinMidpoint

@[expose] public section

open Metric Set MeasureTheory Filter
open scoped InnerProductSpace NNReal Topology
noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {B s δ r t : ℝ} {n : ℕ} {f g : V → ℝ} {e : V} {K L : ℝ≥0}

/-!
## Existence in the strong closure of gradients

We use the direct method in the unweighted space of square integrable
vector fields on the ball. The plate restrictions are imposed on the
approximants. Identification of the limit with the gradient of a Lipschitz
representative is a separate regularity problem.
-/

private theorem pair_bound {a : ℝ}
    (hl : ∀ g, affinePlate s δ r t e g → a ≤ plateScore n B g)
    (hf : affinePlate s δ r t e f) (hg : affinePlate s δ r t e g) :
    8*a + 3/(2*Real.pi)*dist (plateGrad B f) (plateGrad B g)^2 ≤
      4*(plateScore n B f + plateScore n B g) := by
  obtain ⟨_,hK⟩ := hf.1
  obtain ⟨_,hL⟩ := hg.1
  have hm := hl _ (affinePlate_half hf hg)
  linarith only [hm,plateScore_half B n hK hL]

theorem weakMin_cauchy {a : ℝ} {u : ℕ → V → ℝ}
    (hu : ∀ i, affinePlate s δ r t e (u i))
    (ht : Tendsto (fun i => plateScore n B (u i)) atTop (𝓝 a))
    (hl : ∀ g, affinePlate s δ r t e g → a ≤ plateScore n B g) :
    CauchySeq (fun i => plateGrad B (u i)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  let c : ℝ := 3/(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have he : a < a + c*ε^2/8 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  refine ⟨N,fun i hi j hj => ?_⟩
  have h := pair_bound hl (hu i) (hu j)
  have hp : c*dist (plateGrad B (u i)) (plateGrad B (u j))^2 < c*ε^2 := by
    unfold c at *
    linarith only [h,hN i hi,hN j hj]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left hp hc.le)

/-- A minimizing sequence for the actual penalized energy, with strong
convergence of its gradients on the ball. -/
theorem weakMin_exists (B : ℝ) (n : ℕ) (h0 : affinePlate s δ r t e f) :
    ∃ (u : ℕ → V → ℝ) (G : Lp V 2 (volume.restrict (ball (0:V) B))) (a : ℝ),
      (∀ i, affinePlate s δ r t e (u i)) ∧
      Tendsto (fun i => plateScore n B (u i)) atTop (𝓝 a) ∧
      (∀ g, affinePlate s δ r t e g → a ≤ plateScore n B g) ∧
      Tendsto (fun i => plateGrad B (u i)) atTop (𝓝 G) := by
  let S : Set ℝ := {v | ∃ g, affinePlate s δ r t e g ∧ plateScore n B g = v}
  have hS : S.Nonempty := ⟨_,f,h0,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact add_nonneg (dirichlet_nonneg B g)
      (mul_nonneg (by positivity) (plate_cost_nonneg platePenalty B g))
  have hl : ∀ g, affinePlate s δ r t e g → sInf S ≤ plateScore n B g :=
    fun g hg => csInf_le hb ⟨g,hg,rfl⟩
  obtain ⟨v,_,ht,hv⟩ := exists_seq_tendsto_sInf hS hb
  choose u hu he using hv
  have ht' : Tendsto (fun i => plateScore n B (u i)) atTop (𝓝 (sInf S)) := by
    simp_rw [he]
    exact ht
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete (weakMin_cauchy hu ht' hl)
  exact ⟨u,G,sInf S,hu,ht',hl,hG⟩

end Neumann
