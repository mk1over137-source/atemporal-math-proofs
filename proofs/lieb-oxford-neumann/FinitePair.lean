module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import FiniteEnergy

@[expose] public section

/-!
# Correcting the separation of two points

Interpolate both points toward the ends of a diameter parallel to
their difference. Two applications of the parallelogram law control
the total displacement even when the prescribed gap is the diameter.
-/

noncomputable section
namespace Neumann
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem pair_displacement {u v p : V} {b d : ℝ}
    (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) (hd : ‖u-v‖ = d)
    (hp : ‖(p-u) - (-p-v)‖ = 2*b-d) :
    (‖p-u‖ + ‖-p-v‖)^2 ≤ 4*b*(2*b-d) := by
  have h₁ := parallelogram_law_with_norm_mul ℝ u v
  have h₂ := parallelogram_law_with_norm_mul ℝ (p-u) (-p-v)
  rw [hd] at h₁
  rw [hp, show p-u+(-p-v) = -(u+v) by abel, norm_neg] at h₂
  nlinarith only [h₁, h₂, pow_le_pow_left₀ (norm_nonneg _) hu 2,
    pow_le_pow_left₀ (norm_nonneg _) hv 2, sq_nonneg (‖p-u‖ - ‖-p-v‖)]

/-- A separation deficit at most twice the squared mesh size can be
corrected within the closed ball at a total cost linear in the mesh size. -/
theorem pair_repair {u v : V} {b s h : ℝ} (hb : 0 < b) (hs : 0 < s) (hsb : s ≤ 2*b)
    (hh : 0 < h) (hs' : 2*h^2 < s) (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b)
    (hd : s - 2*h^2 ≤ dist u v) :
    ∃ a c : V, ‖a‖ ≤ b ∧ ‖c‖ ≤ b ∧ s ≤ dist a c ∧
      dist a u + dist c v ≤ 2*Real.sqrt (2*b)*h := by
  by_cases huv : s ≤ dist u v
  · refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [dist_self, dist_self, zero_add]
    positivity
  let d := dist u v
  have hnorm : ‖u-v‖ = d := (dist_eq_norm u v).symm
  have hd₀ : 0 < d := lt_of_lt_of_le (sub_pos.mpr hs') hd
  have hds : d < s := lt_of_not_ge huv
  have hdb : 0 < 2*b-d := sub_pos.mpr (hds.trans_le hsb)
  let e := d⁻¹ • (u-v)
  have he : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (u-v) from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      hnorm, inv_mul_cancel₀ hd₀.ne']
  have he' : d • e = u-v := smul_inv_smul₀ hd₀.ne' _
  let p := b • e
  have hp : ‖p‖ = b := by
    rw [show p = b • e from rfl, norm_smul, he, mul_one, Real.norm_of_nonneg hb.le]
  have hp' : (p-u) - (-p-v) = (2*b-d) • e := by
    rw [sub_smul, he', mul_smul, two_smul]
    change (p-u) - (-p-v) = p+p-(u-v)
    abel
  let t := (s-d)/(2*b-d)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hds.le) hdb.le
  have ht₁ : t ≤ 1 := (div_le_one hdb).mpr (sub_le_sub_right hsb d)
  have ht : t*(2*b-d) = s-d := div_mul_cancel₀ _ hdb.ne'
  let move := fun (x y : V) => x + t • (y-x)
  have inside (x y : V) (hx : ‖x‖ ≤ b) (hy : ‖y‖ = b) : ‖move x y‖ ≤ b := by
    rw [show move x y = (1-t) • x + t • y by unfold move; module]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁),
      Real.norm_of_nonneg ht₀, hy]
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)]
  refine ⟨move u p, move v (-p), inside _ _ hu hp, inside _ _ hv ((norm_neg _).trans hp), ?_, ?_⟩
  · have hsep : move u p - move v (-p) = s • e := by
      calc
        _ = (u-v) + t • ((p-u) - (-p-v)) := by unfold move; module
        _ = (d + t*(2*b-d)) • e := by rw [add_smul, he', mul_smul, hp']
        _ = s • e := by rw [ht, add_sub_cancel]
    rw [dist_eq_norm, hsep, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
  · have bound := pair_displacement hu hv hnorm (p := p) (by
      rw [hp', norm_smul, he, mul_one, Real.norm_of_nonneg hdb.le])
    have moved (x y : V) : dist (move x y) x = t*‖y-x‖ := by
      rw [dist_eq_norm, show move x y - x = t • (y-x) by unfold move; abel,
        norm_smul, Real.norm_of_nonneg ht₀]
    rw [moved, moved, ← mul_add]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ t^2 * (4*b*(2*b-d)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left bound (sq_nonneg t)
      _ = 4*b * (t*(s-d)) := by rw [← ht]; ring
      _ ≤ 4*b * (2*h^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hds.le) ht₁).trans
          (by change s - 2*h^2 ≤ d at hd; linarith only [hd])
      _ = (2*Real.sqrt (2*b)*h)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring

end Neumann
