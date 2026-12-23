module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteRate

@[expose] public section

open Filter Set
open scoped Topology
noncomputable section
namespace Neumann
local notation "X" => (ℝ × ℝ) × (ℝ × ℝ)

/-- Each tuple records the two radii, an energy and a penalty. -/
def poleScore (n : ℕ) (x : X) : ℝ := x.2.1 + ((n : ℝ) + 1) * x.2.2

/-- If every penalized minimum lies at the outer radii, so does a
zero-penalty competitor within the energy budget of the original trial. -/
theorem penalty_selection {K : Set X} {b A : ℝ}
    (hK : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2)
    (ht : ∃ x ∈ K, x.2.1 ≤ A ∧ x.2.2 = 0)
    (hm : ∀ n : ℕ, ∀ x ∈ K, IsMinOn (poleScore n) K x → x.1 = (b,b)) :
    ∃ x ∈ K, x.1 = (b,b) ∧ x.2.1 ≤ A ∧ x.2.2 = 0 := by
  obtain ⟨y,hy,hyA,hy0⟩ := ht
  have hc (n : ℕ) : Continuous (poleScore n) := by
    unfold poleScore
    fun_prop
  choose x hx hmin using fun n => hK.exists_isMinOn ⟨y,hy⟩ (hc n).continuousOn
  have hscore (n : ℕ) : (x n).2.1 + ((n : ℝ) + 1) * (x n).2.2 ≤ A := by
    apply (isMinOn_iff.mp (hmin n) y hy).trans
    simpa only [poleScore, hy0, mul_zero, add_zero] using hyA
  have he (n : ℕ) : (x n).2.1 ≤ A :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn _ (hx n)).2)).trans (hscore n)
  have hp (n : ℕ) : (x n).2.2 ≤ A / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_add_of_nonneg_left (hn _ (hx n)).1).trans (hscore n)
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hK.tendsto_subseq hx
  refine ⟨z,hz,?_,le_of_tendsto' hlim.snd_nhds.fst_nhds (fun n => he (φ n)),?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq hlim.fst_nhds tendsto_const_nhds
      (Eventually.of_forall fun n => hm _ _ (hx (φ n)) (hmin (φ n)))
  · have hdiv : Tendsto (fun n : ℕ => A / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [← mul_div_assoc, mul_one, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul A
    exact le_antisymm (le_of_tendsto_of_tendsto' hlim.snd_nhds.snd_nhds
      (hdiv.comp hφ.tendsto_atTop) (fun n => hp (φ n))) (hn _ hz).2

end Neumann
