import Shellsort.F09PhaseArcLimit
import Shellsort.F09PhaseCross
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Shellsort.F09.Rate
open Real Set

/-- For a contraction, a one-step error proportional to the defect from
one remains bounded at every power, uniformly in the number of trials. -/
private theorem powers {a b E : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1)
    (hE : 0≤E) (err : |a-b| ≤ E*(1-b)) (m : ℕ) : |a^m-b^m| ≤ E := by
  induction m with
  | zero => simpa using hE
  | succ m ih =>
    rw [show a^(m+1)-b^(m+1)=a^m*(a-b)+b*(a^m-b^m) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ha.1 m),abs_of_nonneg hb.1]
    have x := mul_le_mul (pow_le_one₀ (n:=m) ha.1 ha.2) err (abs_nonneg _) zero_le_one
    linarith only [x,mul_le_mul_of_nonneg_left ih hb.1]

private theorem gaussian_step {x : ℝ} (hx : 0≤x) :
    1-x ≤ exp (-x) ∧ exp (-x) ≤ 1-x+x^2 := by
  constructor
  · linarith only [add_one_le_exp (-x)]
  · have hi : exp (-x) ≤ 1/(1+x) := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp x])
    apply hi.trans
    apply (div_le_iff₀ (by positivity : 0<1+x)).mpr
    nlinarith only [pow_nonneg hx 3]

private theorem power_error (p x : ℝ) (hp : p ∈ Icc 0 1) (hx : 0≤x) (m : ℕ) :
    |(1-p*(sin x)^2)^m-exp (-(m:ℝ)*(p*x^2))| ≤ 8*x^2 := by
  let u := p*(sin x)^2
  let B := p*x^2
  have up : 0≤u := mul_nonneg hp.1 (sq_nonneg _)
  have bp : 0≤B := mul_nonneg hp.1 (sq_nonneg _)
  have u1 : u≤1 := (mul_le_mul hp.2 (sin_sq_le_one x) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have expunit : exp (-B) ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr bp)⟩
  have punit : 1-u ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [show -(m:ℝ)*(p*x^2)=(m:ℝ)*(-B) by dsimp [B]; ring,exp_nat_mul]
  change |(1-u)^m-(exp (-B))^m| ≤ _
  by_cases small : x≤1
  · have sx : 0≤sin x := sin_nonneg_of_nonneg_of_le_pi hx (le_trans small (by linarith only [pi_gt_three]))
    have sinL := sin_ge_sub_cube hx
    have sinH := sin_le hx
    have xl : x/2 ≤ sin x := by
      nlinarith only [sinL,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr small),
        mul_nonneg hx (sub_nonneg.mpr small),hx]
    have bU : B ≤ 4*u := by
      have sq := mul_self_le_mul_self (by positivity : 0≤x/2) xl
      dsimp [u,B]; nlinarith only [mul_le_mul_of_nonneg_left sq hp.1]
    have bX : B ≤ x^2 := by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_right hp.2 (sq_nonneg x)]
    have d1 : 0≤B-u := by
      dsimp [u,B]; nlinarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self sx sinH) hp.1]
    have diff : B-u ≤ (4/3)*u*x^2 := by
      have a : x-sin x ≤ x^3/6 := by linarith
      have b : x+sin x ≤ 2*x := by linarith
      have d := mul_le_mul a b (by linarith : 0≤x+sin x) (by positivity)
      have dx := mul_le_mul_of_nonneg_left d hp.1
      have ex := mul_le_mul_of_nonneg_right bU (sq_nonneg x)
      dsimp [B,u] at *; nlinarith only [dx,ex]
    have square : B^2 ≤ 4*u*x^2 := by nlinarith only [mul_le_mul bU bX bp (by positivity : 0≤4*u)]
    have ep := gaussian_step bp
    have step : |exp (-B)-(1-u)|≤(8*x^2)*(1-(1-u)) := by
      apply abs_le.mpr
      constructor <;> nlinarith only [ep.1,ep.2,d1,diff,square,mul_nonneg up (sq_nonneg x)]
    rw [abs_sub_comm]
    exact powers expunit punit (by positivity) step m
  · have x1 : 1≤x := (le_of_not_ge small)
    have a := pow_le_one₀ punit.1 punit.2 (n:=m)
    have b := pow_le_one₀ expunit.1 expunit.2 (n:=m)
    apply abs_le.mpr
    constructor <;> nlinarith only [a,b,pow_nonneg punit.1 m,pow_nonneg expunit.1 m,
      mul_self_le_mul_self zero_le_one x1]

def heat (g m : ℕ) (t : ℝ) (k : ℕ) :=
  exp (-4*π^2*((k:ℝ)+1)^2*((m:ℝ)/g^2*v t))

/-- Same Gaussian reference for short and long chains. The estimate holds
for every threshold, including zero and one. -/
theorem mode_error {g m : ℕ} (hg : 0<g) (long : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) (k : ℕ) :
    |phaseHeatCoeff g (m+long.toNat) t k-heat g m t k| ≤
      min 1 (9*(π*((k:ℝ)+1)/g)^2) := by
  let x := π*((k:ℝ)+1)/g
  let P := 4*t*(1-t)
  let u := P*sin x^2
  have xp : 0≤x := by dsimp [x]; positivity
  have p0 : 0≤P := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  have p1 : P≤1 := by dsimp [P]; nlinarith only [sq_nonneg (t-1/2)]
  have D (j : ℕ) : phaseHeatCoeff g j t k=(1-u)^j := by
    unfold phaseHeatCoeff
    rw [binomialDifference_cos_mode,show 2*π*((k:ℝ)+1)/g/2=x by dsimp [x]; ring]
  have center : heat g m t k=exp (-(m:ℝ)*(P*x^2)) := by
    unfold heat v; congr 1; dsimp [P,x]; ring
  have base := power_error P x ⟨p0,p1⟩ xp m
  have Cz := phaseHeatCoeff_unit g (m+long.toNat) t ht k
  have G0 : 0≤heat g m t k := (exp_pos _).le
  have G1 : heat g m t k ≤ 1 := by rw [center]; apply exp_le_one_iff.mpr; nlinarith only [mul_nonneg (Nat.cast_nonneg m) (mul_nonneg p0 (sq_nonneg x))]
  apply le_min
  · exact abs_le.mpr ⟨by linarith [Cz.1],by linarith [Cz.2]⟩
  rw [D,center]
  change |(1-u)^(m+long.toNat)-_| ≤ 9*x^2
  have u1 : u≤1 := (mul_le_mul p1 (sin_sq_le_one x) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have u0 : 0≤u := mul_nonneg p0 (sq_nonneg _)
  have ub : u≤x^2 := by
    have k' : |sin x| ≤ |x| := abs_sin_le_abs
    have sq := (sq_le_sq.mpr k')
    dsimp [u]; nlinarith only [mul_le_mul_of_nonneg_right p1 (sq_nonneg (sin x)),sq]
  cases long with
  | false => simp only [Bool.toNat_false,add_zero]; linarith only [base,sq_nonneg x]
  | true =>
    have extra : |(1-u)^(m+1)-(1-u)^m| ≤ x^2 := by
      rw [pow_succ,show (1-u)^m*(1-u)-(1-u)^m= -((1-u)^m*u) by ring,
        abs_neg,abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr u1) m) u0)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith : 0≤1-u) (by linarith)) u0).trans (by simpa using ub)
    have d := abs_sub_le ((1-u)^(m+1)) ((1-u)^m) (exp (-(m:ℝ)*(P*x^2)))
    change |(1-u)^(m+1)-_|≤_
    linarith only [d,extra,base]

end Shellsort.F09.Rate
end
