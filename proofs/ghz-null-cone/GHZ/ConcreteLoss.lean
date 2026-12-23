/-
Mohan Kolli · https://orcid.org/0009-0008-0270-2045
GHZ proof companion. AI-assisted development with OpenAI Codex.
-/
module

public import GHZ.BinarySupport

/-! A concrete product input and binary comparison set for the loss theorem. -/

@[expose] public section

open scoped InnerProductSpace
namespace ThreeLabel.Binary
noncomputable section

/-- Product tensor formed from three complex pairs. -/
def pureCube (u v w : Bool → ℂ) : Cube :=
  WithLp.toLp 2 (fun ijk => u ijk.1 * v ijk.2.1 * w ijk.2.2)

/-- The two squared moduli sum to one. -/
def unitPair (u : Bool → ℂ) : Prop := ‖u false‖ ^ 2 + ‖u true‖ ^ 2 = 1

/-- Three normalized pairs give a unit product tensor. -/
theorem pure_norm {u v w : Bool → ℂ} (hu : unitPair u) (hv : unitPair v) (hw : unitPair w) :
    ‖pureCube u v w‖ = 1 := by
  have hs : ‖pureCube u v w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold unitPair at hu hv hw
    have h : (‖u false‖ ^ 2 + ‖u true‖ ^ 2) * (‖v false‖ ^ 2 + ‖v true‖ ^ 2) *
        (‖w false‖ ^ 2 + ‖w true‖ ^ 2) = 1 := by rw [hu, hv, hw, one_mul, one_mul]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pureCube, WithLp.ofLp_toLp,
      norm_mul, mul_pow]
    linear_combination h
  nlinarith [norm_nonneg (pureCube u v w)]

/-- The two opposite corners factor into the required real moduli. -/
theorem pure_pair {u v w : Bool → ℂ} (hu : unitPair u) (hv : unitPair v) (hw : unitPair w) :
    ProductPair ‖⟪pureCube u v w, low⟫_ℂ‖ ‖⟪pureCube u v w, high⟫_ℂ‖ := by
  refine ⟨norm_nonneg _, norm_nonneg _, ‖u false‖, ‖u true‖, ‖v false‖, ‖v true‖,
    ‖w false‖, ‖w true‖, hu, hv, hw, ?_, ?_⟩
  · simp [low, EuclideanSpace.inner_single_right, pureCube]
  · simp [high, EuclideanSpace.inner_single_right, pureCube]

/-- The remaining input consists of slice and block data. The binary space,
support estimate and product-pair hypothesis have been discharged. -/
theorem concrete_loss {p loss : ℝ} (slice : 1 - p ≤ loss)
    (block : 1 / 2 < p → ∃ (u v w : Bool → ℂ) (r q a t S : ℝ),
      unitPair u ∧ unitPair v ∧ unitPair w ∧
      ‖⟪pureCube u v w, high⟫_ℂ‖ ≤ ‖⟪pureCube u v w, low⟫_ℂ‖ ∧
      r ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ a ∈ Set.Icc (0 : ℝ) 1 ∧
      t = r * q * a ∧ S * ((1 + r ^ 2) * (1 + q ^ 2) * (1 + a ^ 2)) = 1 ∧
      p = S * ‖1 + (t : ℂ) * (⟪pureCube u v w, low⟫_ℂ + ⟪pureCube u v w, high⟫_ℂ)‖ ^ 2 ∧
      1 - p + S * Metric.infDist (low + high - (t : ℂ) • pureCube u v w) positive ^ 2 ≤ loss) :
    1 / 2 ≤ loss := by
  apply ThreeLabel.conditional_loss (H := Cube) slice
  intro hp
  obtain ⟨u, v, w, r, q, a, t, S, hu, hv, hw, h⟩ := block hp
  exact ⟨positive, low, high, pureCube u v w, r, q, a, t, S, positive_nonempty,
    support_loss, by simp [low], pure_norm hu hv hw, pure_pair hu hv hw, h⟩

end
end ThreeLabel.Binary
