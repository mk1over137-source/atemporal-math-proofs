module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import LiMassCell
public import LiMass

@[expose] public section

/-!
Each rational summand is realized by a feasible trial on the corresponding
rectangle of Yong Li, Hexagon 2612.02335v1, Appendix B.
-/
noncomputable section
open Real Finset
namespace LiMass.Grid

/-- The left endpoint in the first coordinate of a trial rectangle. -/
def tgrid (i : ℕ) : ℝ := ((960+7*i : ℕ):ℝ) / q

/-- The lower endpoint in the second coordinate of a trial rectangle. -/
def agrid (j : ℕ) : ℝ := ((6048+137*j : ℕ):ℝ) / p

/-- Quadratic trial evaluated using the upper first coordinate and lower second coordinate. -/
def trial (T a l z : ℝ) : ℝ :=
  2*l*(1-T^3 - T^2*√(B/a^3)*z)-l^2*(3/4)/a^3

/-- Cell contribution obtained from a fixed feasible trial parameter. -/
def lower (i j : ℕ) (l z : ℝ) : ℝ :=
  coeff (tgrid i) (tgrid (i+1)) (agrid j) (agrid (j+1)) *
    trial (tgrid (i+1)) (agrid j) l z

/-- Replacing the square root in the negative term by its outward integer bound
can only decrease the trial value for a nonnegative slope argument. -/
private theorem scaled_trial {a T d : ℕ} (ha : 0 < a) (hT : T ≤ q) (hd : 0 < d)
    (n L : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    let G : ℕ := (q^3 - T^3) * 25 * 10^12
    let m : ℕ := T^2 * root a * q
    let l := 4*(a:ℝ)^3*L / (3*(p:ℝ)^3*D)
    (10^15*(n:ℝ)*4*a^3*L) / ((d:ℝ)*3*p^3*D^2) * (2*(G:ℝ)-L-50*m*z) ≤
      10^15*((n:ℝ)/d * trial (T/q) (a/p) l z) := by
  intro G m l
  have hq : 0 < q := by decide
  have hD : 0 < D := by decide
  have hl₀ : 0 ≤ l := by unfold l; positivity
  have hG : (G:ℝ)/D = 1 - ((T:ℝ)/q)^3 := by
    unfold G D
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left hT 3)]
    field_simp
  have hM : ((T:ℝ)/q)^2 * √(B/((a:ℝ)/p)^3) ≤ 25*m/(D:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (root_bound ha) (sq_nonneg ((T:ℝ)/q))).trans_eq ?_
    unfold m D
    push_cast
    field_simp
    ring
  rw [algebra n d a L G m D (by exact_mod_cast hd) (by exact_mod_cast ha)
      (by exact_mod_cast hD) z, hG]
  change 10^15 * ((n:ℝ)/d * (2*l*(1-((T:ℝ)/q)^3 - (25*m/(D:ℝ))*z) -
    l^2*(3/4)/((a:ℝ)/p)^3)) ≤ 10^15 * ((n:ℝ)/d * trial (T/q) (a/p) l z)
  unfold trial
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d))
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hM hz))
    (mul_nonneg (by norm_num) hl₀)) le_rfl

/-- The integer lower certificate on any of the 96 × 96 cells is achieved
or improved by a trial parameter in the unit interval. -/
theorem feasible {i j : ℕ} (hi : i < 96) (hj : j < 96) {z : ℝ} (hz : 0 ≤ z) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      ((term i j).1 : ℝ) - ((term i j).2 : ℝ)*z ≤ 10^15*lower i j l z := by
  let t := 960+7*i
  let T := t+7
  let a := 6048+137*j
  let b := a+137
  let G : ℕ := (q^3 - T^3) * 25 * 10^12
  let m : ℕ := T^2 * root a * q
  let L := G - 6*m
  let n := 7*137*q^4*(p^4-b^4)*(ratio t b).1
  let d := 2*p^2*T^5*(U-a)^3*(ratio t b).2
  let N := 10^15*n*4*a^3*L
  let K := d*3*p^3*D^2
  have ht : 960 ≤ t := by unfold t; omega
  have ha : 0 < a := by unfold a; omega
  have ha' : a ≤ 19200 := by unfold a; omega
  have hb : b ≤ p := by unfold b p; omega
  have hl : L ≤ G := Nat.sub_le _ _
  have hg : G ≤ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hT : T ≤ q := by unfold T t q; omega
  have hd : 0 < d := by
    have htu : 0 < T := by unfold T; omega
    have hf := ratio_pos t b (by omega) (by unfold b; omega)
    have hu : 0 < U-a := by unfold U; omega
    have hp : 0 < p := by decide
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hp))
      (Nat.pow_pos htu)) (Nat.pow_pos hu)) hf
  have hD : 0 < D := by decide
  have hK : 0 < K := by
    have hp : 0 < p := by decide
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (by decide)) (Nat.pow_pos hp))
      (Nat.pow_pos hD)
  have ht' : tgrid (i+1) = (T:ℝ)/q := by simp only [tgrid, T, t, Nat.mul_succ, Nat.add_assoc]
  have hb' : agrid (j+1) = (b:ℝ)/p := by simp only [agrid, b, a, Nat.mul_succ, Nat.add_assoc]
  by_cases h0 : L = 0
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have e : term i j = (0,0) := ite_eq_left h0
    simp [e,lower,trial]
  let l : ℝ := 4*(a:ℝ)^3*L / (3*(p:ℝ)^3*D)
  obtain ⟨hl₀,hl₁⟩ := trial_range ha' hl hg
  refine ⟨l,hl₀,hl₁,?_⟩
  have hterm : term i j = (N*(2*G-L)/K, ceil (N*50*m) K) := ite_eq_right h0
  rw [hterm, lower, ht', hb']
  refine (outward N K G L m hK hl hz).trans ?_
  have hk : (n:ℝ)/(d:ℝ) = coeff (tgrid i) (T/q) (agrid j) (b/p) :=
    k_correct ht rfl rfl hb
  unfold N K
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hk]
  exact scaled_trial ha hT hd n L hz

/-- The numerical conclusion for any nonnegative F that dominates a sum of
cell contributions with the indicated rectangle lower estimates. -/
theorem certified {z F : ℝ} (hz : 0 ≤ z) (hF : 0 ≤ F)
    (v : ℕ → ℕ → ℝ)
    (hv : ∀ i < 96, ∀ j < 96, ∀ l : ℝ, 0 ≤ l → l ≤ 1 → lower i j l z ≤ v i j)
    (h : (∑ i ∈ range 96, ∑ j ∈ range 96, v i j) ≤ F) :
    (1/10^6:ℝ)*max (15.25 - 54*z) 0 ≤ F := by
  apply affine_bound hz hF v _ h
  intro i hi j hj
  obtain ⟨l,hl₀,hl₁,hcert⟩ := feasible hi hj hz
  exact hcert.trans (mul_le_mul_of_nonneg_left (hv i hi j hj l hl₀ hl₁) (by norm_num))

end LiMass.Grid
