module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Based on Yong Li, Hexagon 2612.02335v1 (CC BY 4.0), with modifications.
public import LiReduction

@[expose] public section

/-!
Rogers comparison, §4. On a nested flag of compact convex faces the
closest points can be chosen, and their squared Gram form dominates
the regular tetrahedron form on the positive cone. No assumptions on
the relative interior of the closest points are required.
-/
open Set Real
noncomputable section
namespace YongLi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality inequality for a norm minimizer, including boundary minima. -/
theorem closest_inner {S : Set E} {p y : E} (hS : Convex ℝ S)
    (hp : p ∈ S) (hmin : ∀ x ∈ S, ‖p‖ ≤ ‖x‖) (hy : y ∈ S) :
    ‖p‖^2 ≤ inner ℝ p y := by
  let : Nonempty S := ⟨⟨p,hp⟩⟩
  have h : ‖(0:E)-p‖ = ⨅ x : S, ‖(0:E)-x‖ := by
    symm
    apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · intro x
      simpa using hmin x x.property
    · intro r hr
      exact ⟨⟨p,hp⟩,hr⟩
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hS hp).mp h y hy
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
  linarith

/-- Expand the squared norm of a nonnegative combination of three vectors into Gram terms. -/
theorem flag_norm_expand (p₁ p₂ p₃ : E) {t₁ t₂ t₃ : ℝ}
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) :
    ‖t₁ • p₁ + t₂ • p₂ + t₃ • p₃‖^2 =
      t₁^2*‖p₁‖^2 + t₂^2*‖p₂‖^2 + t₃^2*‖p₃‖^2 +
      2*t₁*t₂*inner ℝ p₁ p₂ + 2*t₁*t₃*inner ℝ p₁ p₃ +
      2*t₂*t₃*inner ℝ p₂ p₃ := by
  simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg h₁,Real.norm_of_nonneg h₂,Real.norm_of_nonneg h₃]
  ring

/-- Gram comparison for a flag of a facet, edge and vertex. -/
theorem flag_gram {S₁ S₂ S₃ : Set E} (c₁ : Convex ℝ S₁) (c₂ : Convex ℝ S₂)
    (h₂₁ : S₂ ⊆ S₁) (h₃₂ : S₃ ⊆ S₂) {p₁ p₂ p₃ : E}
    (m₁ : p₁ ∈ S₁) (m₂ : p₂ ∈ S₂) (m₃ : p₃ ∈ S₃)
    (a₁ : ∀ y ∈ S₁, ‖p₁‖ ≤ ‖y‖) (a₂ : ∀ y ∈ S₂, ‖p₂‖ ≤ ‖y‖)
    (b₁ : 1 ≤ ‖p₁‖^2) (b₂ : 4/3 ≤ ‖p₂‖^2) (b₃ : 3/2 ≤ ‖p₃‖^2)
    {t₁ t₂ t₃ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) :
    (t₁+t₂+t₃)^2 + (t₂+t₃)^2/3 + t₃^2/6 ≤ ‖t₁ • p₁ + t₂ • p₂ + t₃ • p₃‖^2 := by
  have h12 := b₁.trans (closest_inner c₁ m₁ a₁ (h₂₁ m₂))
  have h13 := b₁.trans (closest_inner c₁ m₁ a₁ (h₂₁ (h₃₂ m₃)))
  have h23 := b₂.trans (closest_inner c₂ m₂ a₂ (h₃₂ m₃))
  rw [flag_norm_expand _ _ _ h₁ h₂ h₃]
  linarith only [mul_le_mul_of_nonneg_left b₁ (sq_nonneg t₁),
    mul_le_mul_of_nonneg_left b₂ (sq_nonneg t₂),mul_le_mul_of_nonneg_left b₃ (sq_nonneg t₃),
    mul_le_mul_of_nonneg_left h12 (mul_nonneg h₁ h₂),
    mul_le_mul_of_nonneg_left h13 (mul_nonneg h₁ h₃),
    mul_le_mul_of_nonneg_left h23 (mul_nonneg h₂ h₃)]

/-- Choose closest points on nested compact sets to realize the lower Gram estimate. -/
theorem compact_flag_gram {S₁ S₂ S₃ : Set E}
    (k₁ : IsCompact S₁) (k₂ : IsCompact S₂) (k₃ : IsCompact S₃)
    (c₁ : Convex ℝ S₁) (c₂ : Convex ℝ S₂)
    (h₂₁ : S₂ ⊆ S₁) (h₃₂ : S₃ ⊆ S₂) (hn : S₃.Nonempty)
    (d₁ : ∀ x ∈ S₁, 1 ≤ ‖x‖) (d₂ : ∀ x ∈ S₂, √(4/3) ≤ ‖x‖)
    (d₃ : ∀ x ∈ S₃, √(3/2) ≤ ‖x‖) :
    ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, ∃ p₃ ∈ S₃,
      (∀ y ∈ S₁, ‖p₁‖ ≤ ‖y‖) ∧ (∀ y ∈ S₂, ‖p₂‖ ≤ ‖y‖) ∧
      (∀ y ∈ S₃, ‖p₃‖ ≤ ‖y‖) ∧
      ∀ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
        (t₁+t₂+t₃)^2 + (t₂+t₃)^2/3 + t₃^2/6 ≤ ‖t₁ • p₁ + t₂ • p₂ + t₃ • p₃‖^2 := by
  obtain ⟨p₁,m₁,h₁⟩ := k₁.exists_isMinOn ((hn.mono h₃₂).mono h₂₁) continuous_norm.continuousOn
  obtain ⟨p₂,m₂,h₂⟩ := k₂.exists_isMinOn (hn.mono h₃₂) continuous_norm.continuousOn
  obtain ⟨p₃,m₃,h₃⟩ := k₃.exists_isMinOn hn continuous_norm.continuousOn
  have a₁ : ∀ y ∈ S₁, ‖p₁‖ ≤ ‖y‖ := isMinOn_iff.mp h₁
  have a₂ : ∀ y ∈ S₂, ‖p₂‖ ≤ ‖y‖ := isMinOn_iff.mp h₂
  refine ⟨p₁,m₁,p₂,m₂,p₃,m₃,a₁,a₂,isMinOn_iff.mp h₃,?_⟩
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃
  exact flag_gram c₁ c₂ h₂₁ h₃₂ m₁ m₂ m₃ a₁ a₂ (by nlinarith [d₁ _ m₁])
    (Real.sqrt_le_iff.mp (d₂ _ m₂)).2 (Real.sqrt_le_iff.mp (d₃ _ m₃)).2 ht₁ ht₂ ht₃

/-- The regular flag has the comparator Gram form. Here 0, x, y, z
are the vertices of a regular tetrahedron of side length 2. -/
theorem regular_flag_gram {x y z : E}
    (hx : ‖x‖ = 2) (hy : ‖y‖ = 2) (hz : ‖z‖ = 2)
    (hxy : ‖x-y‖ = 2) (hxz : ‖x-z‖ = 2) (hyz : ‖y-z‖ = 2)
    (t₁ t₂ t₃ : ℝ) :
    ‖t₁ • ((1/2:ℝ) • x) + t₂ • ((1/3:ℝ) • (x+y)) +
      t₃ • ((1/4:ℝ) • (x+y+z))‖^2 =
    (t₁+t₂+t₃)^2 + (t₂+t₃)^2/3 + t₃^2/6 := by
  have h12 : inner ℝ x y = 2 := by
    have h := norm_sub_sq_real x y
    rw [hx,hy,hxy] at h
    linarith
  have h13 : inner ℝ x z = 2 := by
    have h := norm_sub_sq_real x z
    rw [hx,hz,hxz] at h
    linarith
  have h23 : inner ℝ y z = 2 := by
    have h := norm_sub_sq_real y z
    rw [hy,hz,hyz] at h
    linarith
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h12,h13,h23,real_inner_comm x y,real_inner_comm x z,real_inner_comm y z]
  simp only [real_inner_self_eq_norm_sq,hx,hy,hz]
  ring

end YongLi
