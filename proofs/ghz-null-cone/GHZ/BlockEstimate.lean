/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BlockEnergy
public import GHZ.BlockSupport

/-! A distance bound from the four low-weight entries of a transformed binary cube. -/

@[expose] public section

namespace ThreeLabel.Ternary
open Binary
noncomputable section

/-- All three minus signs from the omitted column combine into the one subtraction. -/
theorem act_corners (A B C : BMat) (u v w : Bool → ℂ) (t : ℂ) (i j k : Bool) :
    act A B C (low + high - t • pureCube u v w) (i, j, k) =
      A i false * B j false * C k false + A i true * B j true * C k true -
        t * (A i false * u false + A i true * u true) *
          (B j false * v false + B j true * v true) *
          (C k false * w false + C k true * w true) := by
  simp [act, low, high, pureCube]
  ring

/-- A strictly positive lower bound rules out nonzero kernel vectors. -/
private theorem kernel_zero {A : BMat} {d : ℝ} (hd : 0 < d) (ha : Lower A d)
    (x : Bool → ℂ) (h : ∀ i, ∑ j, A i j * x j = 0) (i : Bool) : x i = 0 := by
  have hx := ha x
  simp only [h, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hx
  by_contra hi
  have hp : 0 < ∑ j, ‖x j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))
      (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  exact (mul_pos hd hp).not_ge hx

/-- Keep precisely the entries whose three binary weights sum to a positive number. -/
private def mask (X : Cube) : Cube :=
  WithLp.toLp 2 fun p =>
    if (p.1 && p.2.1) || (p.1 && p.2.2) || (p.2.1 && p.2.2) then X p else 0

/-- The discarded mass is the sum over the corner and its three neighbors. -/
private theorem mask_error (X : Cube) :
    ‖X - mask X‖ ^ 2 = ‖X (false, false, false)‖ ^ 2 + ‖X (false, true, false)‖ ^ 2 +
      ‖X (true, false, false)‖ ^ 2 + ‖X (false, false, true)‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mask]
  ring

/-- Pull the masked cube back along the three factors. The error controls the
distance even if a lower bound vanishes, in which case no inverse is needed. -/
theorem discarded_distance {A B C : BMat} {d e f : ℝ}
    (ha : Lower A (d ^ 2)) (hb : Lower B (e ^ 2)) (hc : Lower C (f ^ 2)) (X : Cube) :
    d ^ 2 * e ^ 2 * f ^ 2 * Metric.infDist X unitaryPositive ^ 2 ≤
      ‖act A B C X (false, false, false)‖ ^ 2 + ‖act A B C X (false, true, false)‖ ^ 2 +
      ‖act A B C X (true, false, false)‖ ^ 2 + ‖act A B C X (false, false, true)‖ ^ 2 := by
  rw [← mask_error]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rcases eq_or_ne e 0 with rfl | he
  · simp
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hd' := sq_pos_of_ne_zero hd
  have he' := sq_pos_of_ne_zero he
  have hf' := sq_pos_of_ne_zero hf
  obtain ⟨Y, hy⟩ := act_surjective hd' he' hf' ha hb hc (mask (act A B C X))
  have mem : Y ∈ unitaryPositive := by
    apply support_pullback A B C (kernel_zero hd' ha) (kernel_zero he' hb) (kernel_zero hf' hc)
    all_goals rw [hy]; rfl
  have hdist := Metric.infDist_le_dist_of_mem (x := X) mem
  rw [dist_eq_norm] at hdist
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hdist 2)
    (by positivity : 0 ≤ d ^ 2 * e ^ 2 * f ^ 2)).trans ?_
  simpa only [act_sub, hy] using act_lower hd'.le he'.le ha hb hc (X - Y)

end
end ThreeLabel.Ternary
