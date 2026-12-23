module
-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import LiMassGrid

@[expose] public section

/-!
Correctness of the common-denominator arithmetic for Yong Li, Hexagon
2612.02335v1, Appendix B. The selected trial need only be feasible.
-/
open Real
noncomputable section
namespace LiMass.Grid

/-- Outer cutoff in ordinary real units. -/
def B : ℝ := 17/5

/-- Cap formula on the domain B*t ≥ 2, where the disjoint case can
only be tangency. The first test is u-v ≥ 2. -/
def cap (t b : ℝ) : ℝ :=
  if 2 ≤ t*(B-2*b) then 1
  else (t*B-2)^2 * (4 + 4*t*B - 3*(t*(B-2*b))^2) / (32 * (b*t)^3)

/-- Weight of a rectangle with endpoints `t, T` and `a, b` including its cap fraction. -/
def coeff (t T a b : ℝ) : ℝ :=
  ((T-t)*(b-a)*(1-b^4)*cap t b) / (2*T^5*(B-a)^3)

/-- The denominator of either branch of the cap ratio is positive at positive indices. -/
theorem ratio_pos (t b : ℕ) (ht : 0 < t) (hb : 0 < b) : 0 < (ratio t b).2 := by
  unfold ratio
  dsimp
  split
  · norm_num
  · dsimp [p,q]; positivity

/-- Converting the integer ratio to real units recovers the cap at admissible corners. -/
theorem ratio_correct {t b : ℕ} (ht : 960 ≤ t) (hb : 0 < b) (hb' : b ≤ p) :
    ((ratio t b).1 : ℝ) / (ratio t b).2 = cap (t/q) (b/p) := by
  have hg : 2 * (q*p) ≤ t*U := by unfold q p U; omega
  have h2 : 2*b ≤ U := by unfold p at hb'; unfold U; omega
  have hc : 2*(q*p) ≤ t*(U-2*b) ↔ (2:ℝ) ≤ (t:ℝ)/q*(B-2*((b:ℝ)/p)) := by
    rw [← Nat.cast_le (α := ℝ)]
    rw [Nat.cast_mul t, Nat.cast_sub h2]
    norm_num [B,p,q,U]
    constructor <;> intro h <;> linarith only [h]
  unfold ratio cap
  dsimp
  split
  next h => rw [ite_eq_left (hc.mp h)]; norm_num
  next h =>
    rw [ite_eq_right (mt hc.mpr h)]
    have had : 3 * (t*(U-2*b))^2 ≤ 4*(q*p)^2 + 4*(t*U)*(q*p) := by
      have hx := Nat.pow_le_pow_left (Nat.le_of_not_ge h) 2
      unfold p q U at hx ⊢
      omega
    dsimp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hg, Nat.cast_sub had]
    have ht' : 0 < t := by omega
    push_cast [Nat.cast_sub h2]
    norm_num [p, q, U, B]
    field_simp
    ring

/-- The ratio of the integer weights equals the real coefficient for one grid step. -/
theorem k_correct {t T a b : ℕ} (ht : 960 ≤ t) (ht' : T = t+7)
    (hb : b = a+137) (hb' : b ≤ p) :
    ((7*137*q^4*(p^4-b^4)*(ratio t b).1 : ℕ) : ℝ) /
      ((2*p^2*T^5*(U-a)^3*(ratio t b).2 : ℕ) : ℝ) =
      coeff (t/q) (T/q) (a/p) (b/p) := by
  have hb0 : 0 < b := by omega
  have hp : 0 < (ratio t b).2 := ratio_pos t b (by omega) hb0
  have hu : a < U := by unfold p at hb'; unfold U; omega
  unfold coeff
  rw [← ratio_correct ht hb0 hb',Nat.cast_mul,Nat.cast_mul _ (p^4-b^4),
      Nat.cast_sub (Nat.pow_le_pow_left hb' 4)]
  push_cast [Nat.cast_sub hu.le]
  have ht1 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hu1 : (0:ℝ) < (U:ℝ) - a := sub_pos.mpr (by exact_mod_cast hu)
  have hv : B - (a:ℝ)/p = ((U:ℝ) - a) / p := by
    norm_num [p,B,U]
    ring
  have hd : (T:ℝ)/q - (t:ℝ)/q = 7/(q:ℝ) := by rw [ht']; push_cast; ring
  have he : (b:ℝ)/p - (a:ℝ)/p = 137/(p:ℝ) := by rw [hb]; push_cast; ring
  rw [hd, he, hv]
  have hp0 : 0 < p := by decide
  have hq0 : 0 < q := by decide
  field_simp [ne_of_gt hu1]
  ring

/-- Rounding the scaled square root upward gives a real upper bound after rescaling. -/
theorem root_bound {a : ℕ} (ha : 0 < a) :
    √(B / ((a:ℝ)/p)^3) ≤ (root a : ℝ) / 10^12 := by
  have h : 10^24*U*p^2 < root a * root a * a^3 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < a^3)).mp
    exact Nat.lt_succ_sqrt _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h' : (10:ℝ)^24*U*p^2 < (root a:ℝ)*root a * (a:ℝ)^3 := by exact_mod_cast h
  norm_num [U,p,B] at h' ⊢
  field_simp
  linarith only [h']

/-- For a positive divisor, the integer ceiling controls the real quotient from above. -/
theorem ceil_bound (n d : ℕ) (hd : 0 < d) : (n:ℝ) / d ≤ (ceil n d : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  rw [mul_add, mul_one, mul_comm d] at h
  unfold ceil
  exact_mod_cast (show n ≤ (n+d-1)/d*d by omega)

/-- Outward rounding of both the intercept and the slope. -/
theorem outward (n d G L m : ℕ) (hd : 0 < d) (hl : L ≤ G) {z : ℝ} (hz : 0 ≤ z) :
   ((n*(2*G-L)/d : ℕ) : ℝ) - (ceil (n*50*m) d : ℝ)*z ≤
      (n:ℝ)/d * (2*(G:ℝ)-L-50*m*z) := by
  have h₁ : ((n*(2*G-L)/d : ℕ) : ℝ) ≤ ((n*(2*G-L) : ℕ):ℝ) / d := Nat.cast_div_le
  have h₂ := mul_le_mul_of_nonneg_right (ceil_bound (n*50*m) d hd) hz
  refine (sub_le_sub h₁ h₂).trans ?_
  rw [Nat.cast_mul, Nat.cast_sub (show L ≤ 2*G by omega)]
  push_cast
  exact le_of_eq (by ring)

/-- Reassemble the integer ratios as the physical trial expression. -/
theorem algebra (n d a L G m H0 : ℝ) (hd : 0 < d) (ha : 0 < a) (hH : 0 < H0)
    (z : ℝ) :
    let l := 4*a^3*L/(3*(p:ℝ)^3*H0)
    (10^15*n*4*a^3*L)/(d*3*(p:ℝ)^3*H0^2) * (2*G-L-50*m*z) =
      10^15*(n/d*(2*l*(G/H0 - (25*m/H0)*z)-l^2*(3/4)/(a/p)^3)) := by
  have hp : 0 < p := by decide
  dsimp only
  field_simp
  ring

/-- The candidate trial parameter belongs to the unit interval throughout the grid. -/
theorem trial_range {a L G : ℕ} (ha : a ≤ 19200) (h : L ≤ G) (hg : G ≤ D) :
    0 ≤ 4*(a:ℝ)^3*L / (3*(p:ℝ)^3*D) ∧ 4*(a:ℝ)^3*L / (3*(p:ℝ)^3*D) ≤ 1 := by
  have hp : 0 < p := by decide
  have hd : 0 < D := by decide
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  have ham : 4*a^3 ≤ 3*p^3 := by
    have ht := Nat.pow_le_pow_left ha 3
    norm_num [p] at *
    omega
  exact_mod_cast Nat.mul_le_mul ham (h.trans hg)

end LiMass.Grid
