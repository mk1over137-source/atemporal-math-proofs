module
-- mk1over137-source | ORCID iD 0009-0008-0270-2045
public import TransportBase

@[expose] public section

/-!
Two radii at a site. An eligible observation ball contains the site
and has relative oscillation at most 0.08. Compactness gives actual maxima.
-/
open Set Metric MeasureTheory
noncomputable section
namespace Neumann.Endpoint.Transport
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {r : V → ℝ} {x y v : V}

/-- Centers whose closed ball contains `x` and whose surrounding radii oscillate by at most
8%. -/
def elig (r : V → ℝ) (x : V) :=
  {y : V | dist y x ≤ r y ∧ relativeOsc r 2.415 y ≤ 0.08}

/-- Infimum of the radius in the comparison neighborhood of `y`. -/
def bottom (r : V → ℝ) (y : V) :=
  sInf (r '' closedBall y (2.415 * r y))

/-- Supremum of the radii at eligible centers for the site `x`. -/
def large (r : V → ℝ) (x : V) := sSup (r '' elig r x)

/-- Supremum of the neighborhood lower bounds over centers eligible for `x`. -/
def small (r : V → ℝ) (x : V) := sSup (bottom r '' elig r x)

theorem bottom_cont (hr : Continuous r) (hp : ∀ a, 0 < r a) : Continuous (bottom r) := by
  let f : V → V → ℝ := fun a t => r (a + r a • t)
  have hc : Continuous (fun p : V × V => f p.1 p.2) :=
    hr.comp (continuous_fst.add ((hr.comp continuous_fst).smul continuous_snd))
  have hrepr : bottom r = fun a => sInf (f a '' closedBall (0 : V) 2.415) := by
    funext a
    unfold bottom
    apply congrArg sInf
    ext b
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(r a)⁻¹ • (t - a), ?_, ?_⟩
      · rw [mem_closedBall,dist_eq_norm] at ht
        rw [mem_closedBall_zero_iff, norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp a)).le,
          inv_mul_le_iff₀ (hp a)]
        linarith only [ht]
      · simp [f,smul_inv_smul₀ (hp a).ne']
    · rintro ⟨t, ht, rfl⟩
      refine ⟨a + r a • t, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at ht
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hp a).le, mul_comm (2.415 : ℝ)]
      exact mul_le_mul_of_nonneg_left ht (hp a).le
  rw [hrepr]
  exact (isCompact_closedBall (0 : V) 2.415).continuous_sInf hc

theorem osc_cont (hr : Continuous r) (hp : ∀ a, 0 < r a) :
    Continuous (relativeOsc r 2.415) := by
  have hx : relativeOsc r 2.415 = packOsc r 2.415 :=
    funext fun a => (packOsc_physical hr hp (by norm_num) a).symm
  rw [hx]
  exact packOsc_continuous hr hp _

theorem bottom_range (hr : Continuous r) (hp : ∀ a, 0 < r a)
    (hv : dist v y ≤ 2.415 * r y) :
    bottom r y ≤ r v ∧ r v ≤ bottom r y + relativeOsc r 2.415 y * r y := by
  have hk := (isCompact_closedBall y (2.415 * r y)).image hr
  have hm : r v ∈ r '' closedBall y (2.415 * r y) := ⟨v,mem_closedBall.mpr hv,rfl⟩
  refine ⟨csInf_le hk.bddBelow hm,?_⟩
  unfold relativeOsc bottom
  rw [div_mul_cancel₀ _ (hp y).ne', add_sub_cancel]
  exact le_csSup hk.bddAbove hm

theorem elig_basic (hr : Continuous r) (hp : ∀ a, 0 < r a)
    (hy : y ∈ elig r x) :
    ell * r y ≤ bottom r y ∧ bottom r y ≤ r y ∧ bottom r y ≤ r x ∧
      r x ≤ 1.08 * r y := by
  have hp' := hp y
  have ha := bottom_range (y := y) (v := y) hr hp (by rw [dist_self]; positivity)
  have hb := bottom_range (y := y) (v := x) hr hp (by rw [dist_comm]; linarith [hy.1])
  have hd := mul_le_mul_of_nonneg_right hy.2 hp'.le
  unfold ell
  exact ⟨by linarith,ha.1,hb.1,by linarith⟩

theorem elig_compact (hr : Continuous r) (hp : ∀ a, 0 < r a) (x : V) :
    IsCompact (elig r x) := by
  apply (isCompact_closedBall x (r x / ell)).of_isClosed_subset
  · exact (isClosed_le (continuous_id.dist continuous_const) hr).inter
      (isClosed_le (osc_cont hr hp) continuous_const)
  · intro y hy
    obtain ⟨ha,_,hb,_⟩ := elig_basic hr hp hy
    rw [mem_closedBall,le_div_iff₀ (by norm_num [ell] : 0 < ell),mul_comm]
    exact (mul_le_mul_of_nonneg_left hy.1 (by norm_num [ell] : 0 ≤ ell)).trans (ha.trans hb)

theorem radii_witness (hr : Continuous r) (hp : ∀ a, 0 < r a) (h : (elig r x).Nonempty) :
    (∃ y ∈ elig r x, r y = large r x ∧ ∀ z ∈ elig r x, r z ≤ large r x) ∧
    (∃ y ∈ elig r x, bottom r y = small r x ∧ ∀ z ∈ elig r x, bottom r z ≤ small r x) := by
  have hc := elig_compact hr hp x
  constructor
  · obtain ⟨y,hy,he,hm⟩ := hc.exists_sSup_image_eq_and_ge h hr.continuousOn
    exact ⟨y,hy,he.symm,fun z hz => (hm z hz).trans he.ge⟩
  · obtain ⟨y,hy,he,hm⟩ := hc.exists_sSup_image_eq_and_ge h (bottom_cont hr hp).continuousOn
    exact ⟨y,hy,he.symm,fun z hz => (hm z hz).trans he.ge⟩

theorem both_radii (hr : Continuous r) (hp : ∀ a, 0 < r a) (x : V) :
    0 ≤ large r x ∧ ell * large r x ≤ small r x ∧ small r x ≤ large r x := by
  rcases (elig r x).eq_empty_or_nonempty with h|h
  · simp [large,small,h]
  obtain ⟨⟨y,hy,ey,hm⟩,⟨v,hv,ev,hn⟩⟩ := radii_witness hr hp h
  refine ⟨(hp y).le.trans ey.le,?_,?_⟩
  · rw [← ey]
    exact (elig_basic hr hp hy).1.trans (hn y hy)
  · rw [← ev]
    exact (elig_basic hr hp hv).2.1.trans (hm v hv)

theorem small_measurable (hr : Continuous r) (hp : ∀ a, 0 < r a) :
    Measurable (small r) := by
  apply measurable_of_Ici
  intro t
  by_cases ht : t ≤ 0
  · have hall : small r ⁻¹' Ici t = univ := by
      ext x
      obtain ⟨hx,hx',_⟩ := both_radii hr hp x
      change t ≤ small r x ↔ _
      exact iff_of_true (ht.trans ((mul_nonneg (by norm_num [ell] : 0 ≤ ell) hx).trans hx'))
        (mem_univ x)
    rw [hall]
    exact MeasurableSet.univ
  let F := {p : V × V | p.2 ∈ elig r p.1 ∧ t ≤ bottom r p.2}
  have hF : IsClosed F := by
    exact ((isClosed_le (continuous_snd.dist continuous_fst) (hr.comp continuous_snd)).inter
      (isClosed_le ((osc_cont hr hp).comp continuous_snd) continuous_const)).inter
      (isClosed_le continuous_const ((bottom_cont hr hp).comp continuous_snd))
  have he : small r ⁻¹' Ici t = Prod.fst '' F := by
    ext x
    change t ≤ small r x ↔ _
    constructor
    · intro hx
      rcases (elig r x).eq_empty_or_nonempty with h|h
      · simp [small,h,ht] at hx
      obtain ⟨y,hy,ey,_⟩ := (radii_witness hr hp h).2
      exact ⟨(x,y), ⟨hy,hx.trans ey.ge⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hy,hb⟩,rfl⟩
      obtain ⟨_,_,_,hm⟩ := (radii_witness hr hp (nonempty_of_mem hy)).2
      exact hb.trans (hm _ hy)
  rw [he]
  have he' : F = ⋃ n : ℕ, closedBall (0 : V × V) (n:ℝ) ∩ F := by
    ext p
    simp only [mem_iUnion,mem_inter_iff,mem_closedBall_zero_iff]
    exact ⟨fun hp' => (exists_nat_ge ‖p‖).imp fun _ hn => ⟨hn,hp'⟩,fun ⟨_,_,hf⟩ => hf⟩
  rw [he', image_iUnion]
  exact MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall _ _).inter_right hF).image continuous_fst).measurableSet

theorem small_comparison (hr : Continuous r) (hp : ∀ a, 0 < r a)
    (x : V) (hs : 0 < small r x) (v : V) (hv : ‖v-x‖ < D * small r x) :
    small r x ≤ r v ∧ ell * r v ≤ small r x := by
  rcases (elig r x).eq_empty_or_nonempty with h|h
  · simp [small,h] at hs
  obtain ⟨y,hy,ey,_⟩ := (radii_witness hr hp h).2
  obtain ⟨ha,hb,_,_⟩ := elig_basic hr hp hy
  have hvy : dist v y ≤ 2.415 * r y := by
    have htri := dist_triangle v x y
    rw [dist_comm x y,dist_eq_norm v x] at htri
    linarith only [htri, hv, mul_lt_mul_of_pos_right D_high hs, hb, ey, hy.1, hp y]
  obtain ⟨hc,hd⟩ := bottom_range hr hp hvy
  rw [← ey]
  unfold ell at *
  exact ⟨hc,by linarith only [hd,ha,mul_le_mul_of_nonneg_right hy.2 (hp y).le]⟩

theorem large_comparison (hr : Continuous r) (hp : ∀ a, 0 < r a)
    (x y : V) (hxy : ‖y-x‖ < r y) (hd : relativeOsc r 2.415 y ≤ 0.08) :
    r y ≤ large r x ∧ (1-relativeOsc r 2.415 y)*large r x ≤ small r x := by
  have hy : y ∈ elig r x := ⟨by rw [dist_eq_norm]; exact hxy.le,hd⟩
  obtain ⟨⟨v,hv,ev,hm⟩,⟨_,_,_,hn⟩⟩ := radii_witness hr hp (nonempty_of_mem hy)
  obtain ⟨ha,_,hb,_⟩ := elig_basic hr hp hv
  have hc := (elig_basic hr hp hy).2.2.2
  have hvy : dist v y ≤ 2.415 * r y := by
    have htri := dist_triangle v x y
    rw [dist_comm x y] at htri
    unfold ell at ha
    linarith only [htri,hy.1,hv.1,ha,hb,hc,hp y]
  obtain ⟨_,hf⟩ := bottom_range hr hp hvy
  have hm' := hm y hy
  have hpos : 0 ≤ relativeOsc r 2.415 y := by
    rw [← packOsc_physical hr hp (by norm_num)]
    exact packOsc_nonneg hr hp (by norm_num) y
  exact ⟨hm',by linarith only [hf, ev, hn y hy, mul_le_mul_of_nonneg_left hm' hpos]⟩

end Neumann.Endpoint.Transport
