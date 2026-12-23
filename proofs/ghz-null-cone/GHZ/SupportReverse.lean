/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportPerm

/-! Contraction to zero for the allowed pattern in all six orientations. -/

@[expose] public section

open Filter Topology
namespace ThreeLabel.Ternary

/-- The diagonal one-parameter subgroup has strictly positive weight on every allowed cell. -/
private theorem null_of_fits {X : Tensor} (h : Fits X) : X ∈ nullCone := by
  let a (i : Fin 3) : ℤ := 3 * i.val - 3
  let c (k : Fin 3) : ℤ := 3 * (if k = 0 then 0 else (k.val : ℤ) + 1) - 5
  let d (w : Fin 3 → ℤ) (n : ℕ) (i : Fin 3) := ((1 / 2 : ℂ) ^ w i) ^ n
  let Y (n : ℕ) := move (Matrix.diagonal (d a n)) (Matrix.diagonal (d a n))
    (Matrix.diagonal (d c n)) X
  have hbase : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have det (w : Fin 3 → ℤ) (n : ℕ) (hw : w 0 + w 1 + w 2 = 0) :
      (Matrix.diagonal (d w n)).det = 1 := by
    unfold d
    rw [Matrix.det_diagonal, Finset.prod_pow, Fin.prod_univ_three,
      ← zpow_add₀ hbase, ← zpow_add₀ hbase, hw, zpow_zero, one_pow]
  have lim : Tendsto Y atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => ?_
    simp only [Y, move_diag, d, ← mul_pow, ← zpow_add₀ hbase, Pi.zero_apply]
    by_cases hx : X i j k = 0
    · simp [hx]
    have hw : 0 < a i + a j + c k := by
      have cell : ¬ (i.val + j.val + (if k = 0 then 0 else k.val + 1) < 4) :=
        fun hlt => hx (h i j k hlt)
      unfold a c
      split_ifs at cell ⊢ <;> omega
    have hn : ‖(1 / 2 : ℂ) ^ (a i + a j + c k)‖ < 1 := by
      rw [norm_zpow]
      exact zpow_lt_one₀ (by norm_num) (by norm_num) hw
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (X i j k)
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun n => ?_)
  exact ⟨_, _, _, det a n (by decide), det a n (by decide), det c n (by decide), rfl⟩

/-- Return the contracting matrices to the original bases by unitary conjugation. -/
private theorem null_of_reducible {X : Tensor} (h : Reducible X) : X ∈ nullCone := by
  obtain ⟨U, V, W, h⟩ := h
  have det (T : U3) (A : M3) (ha : A.det = 1) :
      (star T.val * (A * T.val)).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, ha, one_mul, ← Matrix.det_mul,
      Matrix.UnitaryGroup.star_mul_self, Matrix.det_one]
  let f := move (star U.val) (star V.val) (star W.val)
  have cont : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    have hf : Continuous (fun t : Tensor => ((star U.val, star V.val, star W.val), t)) :=
      continuous_const.prodMk continuous_id
    have ht := (continuous_move i j k).comp hf
    exact ht
  have f0 : f 0 = 0 := by
    funext i j k
    simp [f, move]
  change (0 : Tensor) ∈ closure _
  rw [← f0]
  apply map_mem_closure cont (null_of_fits h)
  rintro _ ⟨A, B, C, ha, hb, hc, rfl⟩
  refine ⟨_, _, _, det U A ha, det V B hb, det W C hc, ?_⟩
  unfold f
  rw [move_mul A, move_mul]

/-- Swapping the in-slice directions preserves convergence and interchanges the local factors. -/
private theorem null_of_oriented {X : Tensor} (h : Oriented X) : X ∈ nullCone := by
  rcases h with h | h
  · exact null_of_reducible h
  have cont : Continuous exchange := by unfold exchange; fun_prop
  apply map_mem_closure cont (null_of_reducible h)
  rintro _ ⟨A, B, C, ha, hb, hc, rfl⟩
  refine ⟨B, A, C, hb, ha, hc, ?_⟩
  rw [exchange_move]
  rfl

/-- Undo a cyclic reordering of the tensor factors. -/
private theorem null_of_cycle {X : Tensor} (h : cycleLegs X ∈ nullCone) : X ∈ nullCone := by
  have cont : Continuous (cycleLegs ∘ cycleLegs) := by
    unfold cycleLegs
    fun_prop
  apply map_mem_closure cont h
  rintro _ ⟨A, B, C, ha, hb, hc, rfl⟩
  refine ⟨C, A, B, hc, ha, hb, ?_⟩
  rw [Function.comp_apply, cycle_move, cycle_move]
  rfl

/-- Every unitary image of the allowed support, in any factor order, is null. -/
theorem null_of_pattern {X : Tensor} (h : Pattern X) : X ∈ nullCone := by
  rcases h with h | h | h
  · exact null_of_oriented h
  · exact null_of_cycle (null_of_oriented h)
  · exact null_of_cycle (null_of_cycle (null_of_oriented h))

end ThreeLabel.Ternary
