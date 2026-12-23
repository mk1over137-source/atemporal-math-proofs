module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
public import SmallGap

@[expose] public section

/-!
# Two-sided quadratic bounds for the fixed-gap envelope

Optimizing the comparison radius bounds the envelope from above. The
normalized antipodal trial bounds it from below. Divide both deficits
relative to the affine bound by the prescribed gap squared. The resulting
functions extend continuously to zero, with values differing by M/2.
-/

open Set Filter Metric
open scoped Topology
noncomputable section
namespace Neumann

variable {b B d h Q M : ℝ}

/-- The comparison deficit divided by d², with its continuous value at zero. -/
def optimizedFactor (Q d : ℝ) :=
  let z := optScale 1 Q d
  Q^2 * z^2 * (5 - 2*z) / (64 * (3-z))

/-- The trial deficit divided by the squared gap of the same trial. -/
def trialFactor (Q M h : ℝ) :=
  (64*M + 3*Q^2 + (24*Q*M + 5*Q^3/4)*h) * (1+M*h^2) /
    ((8+3*Q*h)*(4+Q*h)^2)

theorem optimized_factor_eq (hd : 0 < d) (hq : -2*1 ≤ Q*d) :
    let z := optScale 1 Q d
    (8 + 3/4 * Q * d - 16*1 / (z^2 * (3-z))) / d^2 = optimizedFactor Q d := by
  intro z
  obtain ⟨hz, hz', hstat⟩ := optScale_spec zero_lt_one hq
  have he : z - 1 = -(Q*d*z^2)/16 := by
    unfold z
    linarith only [hstat]
  have h3 : 0 < 3-z := by unfold z; linarith only [hz']
  have hg := radiusCost_gain hz hz' hstat
  rw [radiusCost_optimized hz hz' hstat, mul_one 8] at hg
  rw [hg, he]
  change 4*1*(-(Q*d*z^2)/16)^2*(5-2*z)/(z^2*(3-z))/d^2 =
    Q^2*z^2*(5-2*z)/(64*(3-z))
  have hz0 : 0 < z := hz
  field_simp
  ring

theorem trial_factor_eq (hh : 0 < h) (hc : 0 < 8 + 3*Q*h)
    (hl : 0 < 1 + M*h^2) (_hq : 0 < 4 + Q*h) :
    (8 + 3/4 * Q * normalizedGap Q M h - normalizedRatio Q M h) /
      (normalizedGap Q M h)^2 = trialFactor Q M h := by
  rw [trial_remainder Q M h hc hl, normalizedGap, gap,
    show 4*h + Q*h^2 = h*(4+Q*h) by ring]
  unfold trialFactor
  field_simp

theorem optimized_factor_limit (Q : ℝ) :
    Tendsto (optimizedFactor Q) (𝓝 (0 : ℝ)) (𝓝 (3*Q^2/128)) := by
  have hz : Continuous (optScale 1 Q) := by
    unfold optScale
    fun_prop (disch := intro x; positivity)
  have hc : ContinuousAt (optimizedFactor Q) 0 := by
    unfold optimizedFactor
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num [optScale]
  have he : optimizedFactor Q 0 = 3*Q^2/128 := by
    norm_num [optimizedFactor, optScale]
    ring
  rw [← he]
  exact hc

theorem trial_factor_limit (Q M : ℝ) :
    Tendsto (trialFactor Q M) (𝓝 (0 : ℝ)) (𝓝 (3*Q^2/128 + M/2)) := by
  have hc : ContinuousAt (trialFactor Q M) 0 := by
    unfold trialFactor
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have he : trialFactor Q M 0 = 3*Q^2/128 + M/2 := by
    unfold trialFactor
    ring
  rw [← he]
  exact hc

/-- The same optimized factor controls every admissible pair at gap d. -/
theorem gap_optimized_factor (hb : 0 < b) (hbB : b < B)
    (hd : 0 < d) (hdB : d < 4*(B-b)) (hdb : d ≤ 2*b)
    (hne : (gapRatios b B d).Nonempty) :
    optimizedFactor (offset B b) d ≤
      (8 + 3/4 * offset B b * d - gapEnvelope b B d) / d^2 := by
  have hq := offset_gap_lower hb hbB hd (L := 1) (by rw [mul_one]; exact hdb)
  rw [← optimized_factor_eq hd hq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg d)
  apply sub_le_sub_left
  apply csSup_le hne
  rintro _ ⟨f, v, w, hv, hw, hL, hg, rfl⟩
  have he := (gap_energy_bound hb hbB hd hdB hv hw hL hg).1
  have ho := (optimized hb hbB hv hw (L := 1) zero_lt_one (f := f)
    (by simpa only [one_mul] using hL) (hg.symm ▸ hd)
    (by rw [hg, mul_one]; exact hdB)).1
  rw [hg] at ho
  exact (div_le_iff₀ he).mpr ho

/-- Uniform eventual bounds on the quadratic deficit. The two endpoints
need not coincide. No existence of a second derivative is assumed. -/
theorem small_gap_quadratic {b B η : ℝ} (hb : 0 < b) (hbB : b < B) (hη : 0 < η) :
    let Q := offset B b
    let M := slopeError B b
    ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε →
      (8 + 3/4 * Q * d - gapEnvelope b B d) / d^2 ∈
        Icc (3*Q^2/128 - η) (3*Q^2/128 + M/2 + η) := by
  intro Q M
  obtain ⟨_, _, δ, hδ, hbase⟩ := small_gap_bounds hb hbB
  have hlow := (optimized_factor_limit Q).eventually
    (Ioi_mem_nhds (sub_lt_self _ hη))
  have hupp := (trial_factor_limit Q M).eventually
    (Iio_mem_nhds (lt_add_of_pos_right _ hη))
  let S := {h : ℝ | 4*h < b ∧ b+h < B ∧ 0 < 1+M*h^2 ∧
    1+M*h^2 < 4+Q*h ∧ 0 < 8+3*Q*h ∧ h < δ}
  have hopen : IsOpen S := by
    unfold S
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop
  have hz : (0 : ℝ) ∈ S := by simp [S, hb, hbB, hδ]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hopen.mem_nhds hz) (inter_mem hlow hupp))
  refine ⟨ε, hε, ?_⟩
  intro d hd hsmall
  have hi : Icc 0 d ⊆ ball (0 : ℝ) ε := by
    intro h hh
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
    exact hh.2.trans_lt hsmall
  obtain ⟨⟨hdb, hdB, _, hq, _, hdδ⟩, hlo, _⟩ := hsub (hi (right_mem_Icc.mpr hd.le))
  obtain ⟨hne, hbd, _, _⟩ := hbase d hd hdδ
  refine ⟨le_trans (le_of_lt hlo)
    (gap_optimized_factor hb hbB hd (by linarith) (by linarith) hne), ?_⟩
  obtain ⟨h, hh, he⟩ := prescribed_gap (M := M) (Q := Q) hd
    (fun _ hx => (hsub (hi hx)).1.2.2.1) hq
  obtain ⟨⟨hhb, hhB, hl, hqh, hc, _⟩, _, hup⟩ := hsub (hi ⟨hh.1.le, hh.2⟩)
  have hmem : normalizedRatio Q M h ∈ gapRatios b B d := by
    rw [← he]
    exact normalized_trial_mem hb hbB hh.1 hhb hhB hl
  calc
    _ ≤ (8 + 3/4 * Q * d - normalizedRatio Q M h) / d^2 :=
      div_le_div_of_nonneg_right (sub_le_sub_left (le_csSup hbd hmem) _) (sq_nonneg d)
    _ = trialFactor Q M h := by
      rw [← he, trial_factor_eq hh.1 hc hl (hl.trans hqh)]
    _ ≤ _ := le_of_lt hup

end Neumann
