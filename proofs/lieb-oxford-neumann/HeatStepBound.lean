module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import HeatCostBase

@[expose] public section

/-! # Moving the two centers by repeated finite steps

A quadratic error per move costs order 1/N in total. At each point
where we use a one-step estimate, both centers are feasible for the
original separation constraint. -/

open Set
noncomputable section
namespace Neumann

theorem heatWeight_antitone {m : ℝ} (B : ℝ) (hm : 0 ≤ m) :
    AntitoneOn (heatWeight B m) (Ici 0) := by
  intro x _ y _ hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub_right hxy B)) 2)
    (neg_nonpos.mpr (by positivity))

variable {b c d s r t : ℝ} {N : ℕ}

theorem heat_step_line (f : ℝ → ℝ) (hr : r ∈ Icc 0 b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hN : 0 < N)
    (step : ∀ x ∈ Icc r b, ∀ a : ℝ, 0 < a → x+a ≤ b →
      f (x+a) ≤ f x + c*a^2 + d) :
    f b ≤ f r + c*b^2/N + N*d := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rcases hr.2.eq_or_lt with h|h
  · rw [h]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ c*b^2/N) (a := f b)).trans
      (le_add_of_nonneg_right (by positivity))
  let a := (b-r)/(N:ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr h) hn
  have he : r+(N:ℝ)*a = b := by
    unfold a
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  have hi (i : ℕ) (hi : i ≤ N) : r + (i:ℝ)*a ∈ Icc r b := by
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (i:ℝ) ≤ N by exact_mod_cast hi) ha.le)).trans_eq he
  have hp (i : ℕ) (hle : i ≤ N) :
      f (r+(i:ℝ)*a) ≤ f r + (i:ℝ)*(c*a^2+d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := hi (i+1) hle
      have h₂ := Nat.le_of_succ_le hle
      have h₃ : r + ((↑(i+1 : ℕ)) : ℝ)*a = r+(i:ℝ)*a+a := by
        rw [Nat.cast_succ]; ring
      rw [h₃] at h₁ ⊢
      have hs := step _ (hi i h₂) _ ha h₁.2
      rw [Nat.cast_succ]
      linarith only [hs,ih h₂]
  have hlast := hp N le_rfl
  rw [he] at hlast
  refine hlast.trans ?_
  have hq : (b-r)^2 ≤ b^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h.le) (sub_le_self _ hr.1) 2
  calc
    _ = f r + c*(b-r)^2/N + N*d := by unfold a; field_simp; ring
    _ ≤ _ := by gcongr

theorem heat_step_bound (I : ℝ → ℝ → ℝ)
    (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hs : s ≤ r + t)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hN : 0 < N)
    (right : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, s ≤ x + y →
      ∀ a : ℝ, 0 < a → x+a ≤ b → I (x+a) y ≤ I x y + c*a^2 + d)
    (left : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, s ≤ x+y →
      ∀ a : ℝ, 0 < a → y+a ≤ b → I x (y+a) ≤ I x y + c*a^2 + d) :
    I b b ≤ I r t + 2*c*b^2/N + 2*N*d := by
  have hx := heat_step_line (fun x => I x t) hr hc hd hN
    (fun x h => right x ⟨hr.1.trans h.1,h.2⟩ t ht
      (hs.trans (add_le_add h.1 le_rfl)))
  have hy := heat_step_line (I b) ht hc hd hN
    (fun y h => left b ⟨hr.1.trans hr.2,le_rfl⟩ y ⟨ht.1.trans h.1,h.2⟩
      (hs.trans (add_le_add hr.2 h.1)))
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [hx,hy]

end Neumann
