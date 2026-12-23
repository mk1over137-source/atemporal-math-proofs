module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import PackNumerics

@[expose] public section

/-!
## Certified comparison of the full packing factors

For the upper bound we prove one polynomial inequality on the whole interval,
without floating-point arithmetic or subdivision. Write u = t - 0.01969,
expand the slack at k = 25/2 and P = 22100, and group as
    C₀(u) + u² C₂(u) + u⁴ C₄(u).
Each Cᵢ is nonnegative throughout the required range.
-/
noncomputable section
open Set Real
namespace Neumann
namespace Example

private theorem polynomial_slack {u : ℝ} (hl : -0.00669 ≤ u) (hu : u ≤ 0.06031) :
    let t := u + 0.01969
    ((1-0.013)^3 - (1-t)^3) * packCoeff (25/2) t ≤ 22100 * t^3 := by
  have h₀ : 0 ≤ 2118823457637806737335356341/8000000000000000000000000000000 +
      (644243163402582849035967/40000000000000000000000000)*u := by linarith
  have h₂ : 0 ≤ 196635743306989720867743/160000000000000000000 +
      (8827177815133566949/400000000000000)*u := by linarith
  have h₄ : 0 ≤ 697150807263/16000000000 + (2928927/400000)*u - (139/8)*u^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ u+1) (by linarith : 0 ≤ 1-u)]
  dsimp only [packCoeff]
  linarith only [h₀, mul_nonneg (sq_nonneg u) h₂, mul_nonneg (show 0 ≤ u^4 by positivity) h₄]

theorem part_upper {t : ℝ} (ht : t ∈ Icc (0.013:ℝ) 0.08) :
    packPart (offset 2.51 2.415) 0.013 t ≤ 22100 := by
  obtain ⟨hl, hu⟩ := ht
  have ht' : 0 < t := by linarith
  have hh : 0 ≤ (1-0.013:ℝ)^3 - (1-t)^3 := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hc : packCoeff (offset 2.51 2.415) t ≤ packCoeff (25/2) t := by
    unfold packCoeff
    gcongr
    linarith only [new_interval.2]
  have hp := polynomial_slack (u := t-0.01969) (by linarith) (by linarith)
  dsimp only at hp
  rw [sub_add_cancel] at hp
  rw [packPart, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hc hh).trans hp

theorem P_upper : packP (offset 2.51 2.415) 0.013 0.08 ≤ 22100 := by
  obtain ⟨t, ht, he, _⟩ := packP_attained (by norm_num : (0:ℝ) < 0.013)
    (by norm_num : (0.013:ℝ) ≤ 0.08) (offset 2.51 2.415)
  rw [he]
  refine max_le ?_ (part_upper ht)
  rw [div_le_iff₀ (by norm_num)]
  linarith only [coeff_at_cutoff.2.1]

theorem P_lower : 22410 ≤ packP (oldCost 2.51 2.415) 0.013 0.08 := by
  have h := packP_dominates (by norm_num : (0:ℝ) < 0.013)
    (by norm_num : (0.013:ℝ) ≤ 0.08) (by norm_num : (0.013:ℝ) < 0.01975)
    (oldCost 2.51 2.415)
  refine le_trans ?_ h
  rw [packWeight, ite_eq_left (by norm_num), min_eq_left (by norm_num)]
  norm_num [oldCost, packCoeff]

theorem factor_upper : packF 2.415 2.51 0.013 0.08 < 518000 := by
  unfold packF
  have hn : 0 < 1 + 3 * Real.log ((1+0.08)/(1-0.08)) := by linarith only [log_band.1]
  calc
    _ ≤ 22100 * 2.51^3 * (1+3*0.1603427 : ℝ) := by
      gcongr
      · exact P_upper
      · exact log_band.2.le
    _ < _ := by norm_num

/-- Packing factor obtained with the reference correction at the same parameter values. -/
def previousFactor : ℝ :=
  packP (oldCost 2.51 2.415) 0.013 0.08 * 2.51^3 * (1+3*Real.log ((1+0.08)/(1-0.08)))

theorem factor_lower : 524000 < previousFactor := by
  unfold previousFactor
  have hn : 0 < 1 + 3 * Real.log ((1+0.08)/(1-0.08)) := by linarith only [log_band.1]
  calc
    _ < 22410 * 2.51^3 * (1+3*0.1603426 : ℝ) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact mul_nonneg (by linarith only [P_lower]) (by norm_num)
      · exact P_lower
      · exact log_band.1.le

theorem factor_comparison :
    packF 2.415 2.51 0.013 0.08 < 518000 ∧ (518000:ℝ) < 524000 ∧ 524000 < previousFactor :=
  ⟨factor_upper, by norm_num, factor_lower⟩

end Example
end Neumann
