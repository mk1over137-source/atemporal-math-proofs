/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.SupportDefs

/-! Two-row unitary changes of basis in dimension three. -/

@[expose] public section

open scoped ComplexConjugate
namespace ThreeLabel.Ternary
noncomputable section

/-- A complex plane rotation as a pair of rows in the identity. -/
private def planeRows (i j : Fin 3) (a b : ℂ) : M3 :=
  Matrix.of fun k l =>
    if k = i then (if l = i then a else 0) + (if l = j then b else 0)
    else if k = j then (if l = i then -conj b else 0) + (if l = j then conj a else 0)
    else if l = k then 1 else 0

private theorem planeRows_apply (i j k : Fin 3) (a b : ℂ) (x : Fin 3 → ℂ) :
    (∑ l, planeRows i j a b k l * x l) =
    if k = i then a * x i + b * x j
    else if k = j then -conj b * x i + conj a * x j else x k := by
  split_ifs with hi hj
  · simp [planeRows, hi, add_mul, ite_mul, Finset.sum_add_distrib]
  · have hji : j ≠ i := fun h => hi (hj.trans h)
    simp [planeRows, hj, hji, add_mul, ite_mul, Finset.sum_add_distrib]
  · simp [planeRows, hi, hj, ite_mul]

private theorem planeRows_unitary {i j : Fin 3} (hij : i ≠ j) {a b : ℂ}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : planeRows i j a b ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hab : a * conj a + b * conj b = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h, Complex.ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff]
  ext k l
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, planeRows_apply, Matrix.one_apply]
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne l k with rfl | hlk
    · simpa [planeRows, hij, hij.symm] using hab
    rcases eq_or_ne l j with rfl | hlj
    · simp [planeRows, hij, hlk]
      ring
    simp [planeRows, hlk, hlk.symm, hlj, hlj.symm]
  rcases eq_or_ne k j with rfl | hkj
  · rcases eq_or_ne l i with rfl | hli
    · simp [planeRows, hki, hij]
      ring
    rcases eq_or_ne l k with rfl | hlk
    · simp [planeRows, hki, hij]
      linear_combination hab
    simp [planeRows, hki, hli, hli.symm, hlk, hlk.symm]
  rcases eq_or_ne l i with rfl | hli
  · simp [planeRows, hki, hkj]
  rcases eq_or_ne l j with rfl | hlj
  · simp [planeRows, hki, hkj, hij.symm]
  simp [planeRows, hki, hkj, hli, hlj]

/-- Realize any nonzero two-term combination as a row, up to a nonzero scale. -/
theorem mix_plane {i j : Fin 3} (hij : i ≠ j) (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (U : U3) (r : ℂ), Plane U i j ∧ r ≠ 0 ∧
      ∀ x : Fin 3 → ℂ, (∑ l, U i l * x l) = r * (a * x i + b * x j) := by
  let d := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by rcases h with ha | hb <;> positivity)
  have hn : ‖a / (d : ℂ)‖ ^ 2 + ‖b / (d : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      div_pow, div_pow, ← add_div, div_eq_iff (by positivity), one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  refine ⟨⟨_, planeRows_unitary hij hn⟩, (d : ℂ)⁻¹, ⟨?_, ?_⟩,
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'), ?_⟩
  · intro x k hi hj
    simp only [planeRows_apply, ite_eq_right hi, ite_eq_right hj]
  · intro x hi hj
    simp only [planeRows_apply, ite_true, ite_eq_right hij.symm, hi, hj, mul_zero,
      add_zero, and_self]
  · intro x
    simp only [planeRows_apply, ite_true]
    ring

/-- Clear row i by a rotation in its plane with j, including the zero pair. -/
theorem clear_plane {i j : Fin 3} (hij : i ≠ j) (a b : ℂ) :
    ∃ U : U3, Plane U i j ∧ ∀ x : Fin 3 → ℂ, x i = a → x j = b →
      (∑ l, U i l * x l) = 0 := by
  by_cases h : b ≠ 0 ∨ -a ≠ 0
  · obtain ⟨U, r, hp, _, hu⟩ := mix_plane hij b (-a) h
    refine ⟨U, hp, fun x hi hj => ?_⟩
    rw [hu, hi, hj]
    ring
  push Not at h
  obtain ⟨U, _, hp, _⟩ := mix_plane hij 1 0 (Or.inl one_ne_zero)
  exact ⟨U, hp, fun x hi hj => (hp.2 x (hi.trans (neg_eq_zero.mp h.2)) (hj.trans h.1)).1⟩

end
end ThreeLabel.Ternary
