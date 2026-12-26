-- Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
-- Written with Anthropic Claude.
module

public import AmbientRegular

/-!
# The star polygon of a petal permutation

An explicit description of the star in `Challenge.lean`. It is the set `regularStar` of
`AmbientRegular.lean`, so its two theorems are available for it.
-/

@[expose] public section

namespace CancellablePetal

open PetalCyclic PetalAmbient Real

/-- The coordinates of a vertex are those of the vertex in the affine chart. -/
theorem axes_vertex (n i h : ℕ) :
    axes (vertex n i h) = ((1, (h : ℝ)), (1 + cos (angle n i)) / 2, sin (angle n i) / 2) := rfl

/-- The tips agree with the equally spaced tips of the chart. -/
theorem axes_vertex_eq {n : ℕ} (i : Fin (2 * n + 1)) (h : ℕ) :
    axes (vertex n i h) = CyclicTips.node (CyclicTips.regularLabels (CyclicTips.label i)) h := by
  have hN : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have key : ∃ m : ℕ, angle n i = 2 * CyclicTips.halfAngle (CyclicTips.label i) + m * (2 * π) := by
    rcases Nat.even_or_odd' i.val with ⟨m, hm | hm⟩
    · refine ⟨m, ?_⟩
      have hp : (CyclicTips.label i).val = m := by
        change PetalGrid.page i = m
        unfold PetalGrid.page
        rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        omega
      rw [CyclicTips.halfAngle, hp, angle, hm]
      push_cast
      field_simp
      ring
    · refine ⟨m, ?_⟩
      have hp : (CyclicTips.label i).val = n + 1 + m := by
        change PetalGrid.page i = n + 1 + m
        unfold PetalGrid.page
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        omega
      rw [CyclicTips.halfAngle, hp, angle, hm]
      push_cast
      field_simp
      ring
  obtain ⟨m, hm⟩ := key
  rw [axes_vertex, hm, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, CyclicTips.node,
    CyclicTips.regularLabels, CyclicTips.angular_point (CyclicTips.half_angle_range _)]

theorem side_eq {A B : EuclideanSpace ℝ (Fin 4)} :
    side A B = onSphere (CyclicTips.side (axes A) (axes B)) := by
  ext x
  simp only [side, onSphere, CyclicTips.side, Set.mem_ofPred_eq, ← map_smul, ← map_add,
    axes.injective.eq_iff]

/-- For at least three strands the star polygon is the star of `AmbientRegular.lean`. -/
theorem star_eq {n : ℕ} (hn : n ≠ 0) (w : Equiv.Perm (Fin (2 * n + 1))) :
    star w = CyclicTips.regularStar w := by
  rw [CyclicTips.regularStar, CyclicTips.orderedStar, ite_eq_right hn, CyclicTips.drawing]
  ext x
  simp only [star, side_eq, axes_vertex_eq, onSphere, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq,
    exists_or]

end CancellablePetal
