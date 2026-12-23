module
-- Credit: @mk1over137-source | ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Written with OpenAI Codex.
public import SharpGap

@[expose] public section

/-!
# Fourth-order residuals for the small-gap envelope

The stationary majorant and the repaired trial give different fourth-order
coefficients. We bound the residual unconditionally, then identify its limit
under a separate hypothesis on the sharp seventh-order energy cost.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace Neumann

variable {b B a Q : ℝ}

/-- The ratio at gap `gap Q h` for an energy `cost Q h + C*h^7`. -/
def quarticRatio (Q C h : ℝ) : ℝ :=
  (4 + Q*h)^3 / (8 + 3*Q*h + C*h^4)

theorem quartic_ratio_eq (Q C : ℝ) {h : ℝ} (hh : 0 < h) :
    quarticRatio Q C h = (gap Q h)^3 / (cost Q h + C*h^7) := by
  rw [show gap Q h = h*(4+Q*h) by unfold gap; ring,
    show cost Q h+C*h^7 = h^3*(8+3*Q*h+C*h^4) by unfold cost; ring, mul_pow]
  exact (mul_div_mul_left _ _ (pow_ne_zero 3 hh.ne')).symm

/-- The removable singularity at h = 0 contributes a factor 1/256 to the
seventh-order cost. No sign restriction on Q or C is needed. -/
theorem quartic_ratio_limit (Q C : ℝ) :
    Tendsto (fun h => (quarticRatio Q C h - cubicModel Q (gap Q h)) / (gap Q h)^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * Q^4 - C/256)) := by
  let F := fun h => -residue Q C h / ((8+3*Q*h+C*h^4)*(4+Q*h)^4)
  have hc : ContinuousAt F 0 := by
    unfold F residue cubicModel gap
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have he : F 0 = -51/131072 * Q^4 - C/256 := by
    unfold F residue cubicModel gap
    ring
  have hd : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < 8 + 3*Q*h + C*h^4 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num)
  rw [← he]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hd] with h hh hden
  have hp : 0 < h := hh
  have hi : (4+Q*h)^3 - (8+3*Q*h+C*h^4)*cubicModel Q (gap Q h) =
      h^4 * -residue Q C h := by
    rw [mul_comm (8+3*Q*h+C*h^4), ← neg_sub, cubic_identity, mul_neg]
  rw [quarticRatio, div_sub' hden.ne', hi, div_div,
    show gap Q h = h*(4+Q*h) by unfold gap; ring, mul_pow, mul_left_comm _ (h^4)]
  exact (mul_div_mul_left _ _ (pow_ne_zero 4 hp.ne')).symm

private theorem eventually_stationary_branch (Q : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < 2 + Q*h :=
  eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num))

/-- Every sufficiently small positive gap comes from a positive h ≤ d.
This transports eventual assertions even for discontinuous envelopes. -/
theorem eventually_of_gap {P : ℝ → Prop}
    (hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), P (gap Q h)) : ∀ᶠ d in 𝓝[>] (0 : ℝ), P d := by
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_stationary_branch Q] with d hd hq
  obtain ⟨h,hh,he⟩ := prescribed_gap (M := 0) (Q := Q) hd.1 (by simp)
    (by simp only [zero_mul, add_zero]; linarith)
  simp only [normalizedGap, zero_mul, add_zero, div_one] at he
  rw [← he]
  exact hsub ⟨hh.1, hh.2.trans_lt hd.2⟩

/-- The optimized comparison itself, as a function of the prescribed gap. -/
theorem optimized_quartic_limit (Q : ℝ) :
    Tendsto (fun d => (16 / ((optScale 1 Q d)^2 * (3-optScale 1 Q d)) -
      cubicModel Q d) / d^4) (𝓝[>] 0) (𝓝 (-51/131072 * Q^4)) := by
  have hl := quartic_ratio_limit Q 0
  rw [zero_div, sub_zero] at hl
  apply tendsto_def.mpr
  intro s hs
  apply eventually_of_gap (Q := Q)
  filter_upwards [eventually_stationary_branch Q, hl hs] with h hq hmem
  have h4 : 0 < 4 + Q*h := by linarith
  have h8 : 0 < 8 + 3*Q*h := by linarith
  have hid : 16 / ((optScale 1 Q (gap Q h))^2 * (3-optScale 1 Q (gap Q h))) =
      quarticRatio Q 0 h := by
    rw [stationary_scale rfl hq, quarticRatio, zero_mul, add_zero,
      show 3 - 4 / (4 + Q*h) = (8 + 3*Q*h)/(4 + Q*h) by field_simp; ring]
    field_simp
    norm_num
  simp only [mem_preimage, hid] at *
  exact hmem

/-- Fourth-order coefficient after subtracting the cubic model. -/
def quarticResidual (b B d : ℝ) : ℝ :=
  (gapEnvelope b B d - cubicModel (offset B b) d) / d^4

/-- The radius and the gap approach zero from the same side. -/
theorem gap_tendsto_right (Q : ℝ) : Tendsto (gap Q) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (gap Q) 0 := by unfold gap; fun_prop
    simpa only [gap, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  · filter_upwards [self_mem_nhdsWithin, eventually_stationary_branch Q] with h hh hq
    rw [mem_Ioi, show gap Q h = h*(4+Q*h) by unfold gap; ring]
    exact mul_pos hh (by linarith)

/-- Any pair of eventual energy comparisons gives an interval for the
normalized residual at every sufficiently small prescribed gap. -/
theorem quartic_window_of_bounds {C₁ C₂ L U : ℝ}
    (bounds : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      quarticRatio (offset B b) C₁ h ≤ gapEnvelope b B (gap (offset B b) h) ∧
      gapEnvelope b B (gap (offset B b) h) ≤ quarticRatio (offset B b) C₂ h)
    (hl : L < -51/131072 * (offset B b)^4 - C₁/256)
    (hu : -51/131072 * (offset B b)^4 - C₂/256 < U) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), quarticResidual b B d ∈ Ioo L U := by
  apply eventually_of_gap (Q := offset B b)
  filter_upwards [bounds, (tendsto_order.mp (quartic_ratio_limit (offset B b) C₁)).1 L hl,
    (tendsto_order.mp (quartic_ratio_limit (offset B b) C₂)).2 U hu] with h hbd hlo hhi
  have hpow : 0 ≤ (gap (offset B b) h)^4 := by positivity
  exact ⟨hlo.trans_le (div_le_div_of_nonneg_right (sub_le_sub hbd.1 le_rfl) hpow),
    lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub hbd.2 le_rfl) hpow) hhi⟩

/-- The repaired trial supplies a finite lower endpoint. The stationary
comparison supplies the upper endpoint with zero extra energy. -/
theorem small_gap_quartic_window (hb : 0 < b) (hbB : b < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] (0 : ℝ),
      quarticResidual b B d ∈ Ioo (-51/131072 * (offset B b)^4 - C/256 - ε)
        (-51/131072 * (offset B b)^4 + ε) := by
  let Q := offset B b
  obtain ⟨C,hC,δ,hδ,ht⟩ := repaired_trial_bound hb hbB
  obtain ⟨_,_,ρ,hρ,hs⟩ := small_gap_bounds hb hbB
  refine ⟨C,hC,fun ε hε => quartic_window_of_bounds (C₁ := C) (C₂ := 0) ?_
    (sub_lt_self _ hε) (by linarith)⟩
  have hg := gap_tendsto_right Q
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_stationary_branch Q,
    hg (Ioo_mem_nhdsGT hρ), hg (Ioo_mem_nhdsGT hb),
    hg (Ioo_mem_nhdsGT (sub_pos.mpr hbB))] with h hh hq hd hdb hdB
  obtain ⟨hne,hbdd,_,_⟩ := hs (gap Q h) hd.1 hd.2
  obtain ⟨r,hr,hlo⟩ := ht h hh.1 hh.2
  refine ⟨?_, ?_⟩
  · rw [quartic_ratio_eq _ _ hh.1]
    exact hlo.trans (le_csSup hbdd hr)
  · rw [quarticRatio, zero_mul, add_zero]
    exact stationary_majorant hb hbB hd.1 (by linarith [hdB.2])
      (by linarith [hdb.2]) hne hh.1 rfl hq

/-- A two-sided fourth-order bound, including existence of finite bounds
for the liminf and limsup. -/
theorem small_gap_quartic_extrema (hb : 0 < b) (hbB : b < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      -51/131072 * (offset B b)^4 - C/256 ≤ liminf (quarticResidual b B) (𝓝[>] 0) ∧
      liminf (quarticResidual b B) (𝓝[>] 0) ≤ limsup (quarticResidual b B) (𝓝[>] 0) ∧
      limsup (quarticResidual b B) (𝓝[>] 0) ≤ -51/131072 * (offset B b)^4 := by
  obtain ⟨C,hC,hw⟩ := small_gap_quartic_window hb hbB
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (quarticResidual b B) :=
    ⟨_, (hw 1 zero_lt_one).mono (fun _ hx => hx.2.le)⟩
  have hl : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (quarticResidual b B) :=
    ⟨_, (hw 1 zero_lt_one).mono (fun _ hx => hx.1.le)⟩
  refine ⟨C,hC,?_,liminf_le_limsup hu hl,?_⟩
  · by_contra! h
    obtain ⟨x,hx,hx'⟩ := exists_between h
    have hlow := le_liminf_of_le hu.isCoboundedUnder_ge
      ((hw _ (sub_pos.mpr hx')).mono (fun _ hz => hz.1.le))
    linarith
  · by_contra! h
    obtain ⟨x,hx,hx'⟩ := exists_between h
    have hhigh := limsup_le_of_le hl.isCoboundedUnder_le
      ((hw _ (sub_pos.mpr hx)).mono (fun _ hz => hz.2.le))
    linarith

theorem small_gap_quartic_upper (hb : 0 < b) (hbB : b < B) :
    limsup (quarticResidual b B) (𝓝[>] 0) ≤ -51/131072 * (offset B b)^4 := by
  obtain ⟨_,_,_,_,hu⟩ := small_gap_quartic_extrema hb hbB
  exact hu

/-- A sharp energy correction of (6a² + o(1))h⁷ yields the exact fourth
coefficient. The required two-sided comparisons are explicit hypotheses. -/
theorem small_gap_quartic_of_bounds
    (bounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      quarticRatio (offset B b) (6*a^2+ε) h ≤ gapEnvelope b B (gap (offset B b) h) ∧
      gapEnvelope b B (gap (offset B b) h) ≤ quarticRatio (offset B b) (6*a^2-ε) h) :
    Tendsto (fun d => (gapEnvelope b B d - cubicModel (offset B b) d) / d^4)
      (𝓝[>] 0) (𝓝 (-51/131072 * (offset B b)^4 - 3*a^2/128)) := by
  let L := -51/131072 * (offset B b)^4 - 3*a^2/128
  have hw (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      quarticResidual b B d ∈ Ioo (L-ε) (L+ε) :=
    quartic_window_of_bounds (bounds ε hε) (by unfold L; linarith) (by unfold L; linarith)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hw (L-x) (sub_pos.mpr hx)] with d hd
    simpa only [sub_sub_cancel, quarticResidual] using hd.1
  · intro x hx
    filter_upwards [hw (x-L) (sub_pos.mpr hx)] with d hd
    simpa only [show L + (x-L) = x by ring, quarticResidual] using hd.2

end Neumann
