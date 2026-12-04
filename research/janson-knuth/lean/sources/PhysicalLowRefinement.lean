import ModeDecay
noncomputable section
namespace Shellsort.JK.Spectrum
open ZMod

/-- All n unperturbed factors keep their common contraction in a comparison
between the next powers. -/
theorem power_difference_sharp {x y : ℂ} {R : ℝ} (hx : ‖x‖≤R) (hy : ‖y‖≤R)
    (n : ℕ) : ‖x^(n+1)-y^(n+1)‖ ≤ (n+1:ℝ)*R^n*‖x-y‖ := by
  have rp := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have split : x^(n+1+1)-y^(n+1+1)=x*(x^(n+1)-y^(n+1))+(x-y)*y^(n+1) := by ring
    have pd := pow_le_pow_left₀ (norm_nonneg y) hy (n+1)
    have bound := add_le_add (mul_le_mul hx ih (norm_nonneg _) rp)
      (mul_le_mul_of_nonneg_left pd (norm_nonneg (x-y)))
    rw [split]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    apply bound.trans_eq
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    ring

private theorem unit_power_distance {v : ℂ} (hv : ‖1+v‖≤1) (n : ℕ) :
    ‖(1+v)^n-1‖≤n*‖v‖ := by
  cases n with
  | zero => simp
  | succ n =>
    have h := power_difference_sharp (x:=1+v) (y:=1) hv (by simp) n
    simpa using h

/-- A block of L fine Bernoulli steps compared with one mass-matched
coarse step, retaining the quadratic frequency factor. -/
theorem block_difference {v : ℂ} (hv : ‖1+v‖≤1) (L : ℕ) :
    ‖(1+v)^L-(1+(L:ℂ)*v)‖ ≤ (L:ℝ)*(L-1)/2*‖v‖^2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have split : (1+v)^(L+1)-(1+((L+1:ℕ):ℂ)*v)=
        ((1+v)^L-(1+(L:ℂ)*v))+((1+v)^L-1)*v := by push_cast; ring
    rw [split]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    calc
      _ ≤ _ := add_le_add ih (mul_le_mul_of_nonneg_right (unit_power_distance hv L) (norm_nonneg _))
      _ = _ := by push_cast; ring

def binFactor {g : ℕ} [NeZero g] (u : ZMod g) (t : ℝ) : ℂ :=
  1-(t:ℂ)+(t:ℂ)*stdAddChar u

private theorem binFactor_eq {g : ℕ} [NeZero g] (u : ZMod g) (t : ℝ) :
    binFactor u t=1+(t:ℂ)*(stdAddChar u-1) := by unfold binFactor; ring

/-- Refine every coarse trial into L equal fine trials. The n remaining
blocks attenuate even when the coarse length is unbounded. -/
theorem bernoulli_refinement {g : ℕ} [NeZero g] (u : ZMod g) (n L : ℕ) (hL : 0<L)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    ‖(binFactor u (t/L)^L)^(n+1)-binFactor u t^(n+1)‖ ≤
      ((n+1:ℝ)*t^2*‖stdAddChar u-1‖^2/2) *
        Real.exp (-(n:ℝ)*t*(1-t)*attenuation u) := by
  let q := t/(L:ℝ)
  have lp : (0:ℝ)<L := by exact_mod_cast hL
  have oneL : (1:ℝ)≤L := by exact_mod_cast hL
  have q0 : 0≤q := div_nonneg ht.1 lp.le
  have qle : q≤t := (div_le_iff₀ lp).mpr (by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr oneL)])
  have qid : (L:ℝ)*q=t := by dsimp [q]; field_simp
  have qnorm := bernoulli_norm_le_one u (show q∈Set.Icc (0:ℝ) 1 from ⟨q0,qle.trans ht.2⟩)
  have raw := block_difference (v:=(q:ℂ)*(stdAddChar u-1)) (by rwa [←binFactor_eq]) L
  have Lq : (L:ℂ)*(q:ℂ)=(t:ℂ) := by exact_mod_cast qid
  rw [←binFactor_eq,←mul_assoc,Lq,←binFactor_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg q0] at raw
  have loss : ‖binFactor u q^L-binFactor u t‖≤t^2*‖stdAddChar u-1‖^2/2 := by
    apply raw.trans
    rw [←qid]
    nlinarith only [mul_nonneg (mul_nonneg lp.le (sq_nonneg q)) (sq_nonneg ‖stdAddChar u-1‖)]
  let R := Real.exp (-t*(1-t)*attenuation u)
  have ca : ‖binFactor u t‖≤R := bernoulli_norm_exp _ _
  have fa : ‖binFactor u q^L‖≤R := by
    rw [norm_pow]
    have p := pow_le_pow_left₀ (norm_nonneg _) (bernoulli_norm_exp q u) L
    apply p.trans
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have aq := mul_le_mul_of_nonneg_right (sub_le_sub_left qle 1) (mul_nonneg ht.1 (attenuation_nonneg u))
    linear_combination aq - ((1-q)*attenuation u)*qid
  have upper := power_difference_sharp fa ca n
  apply upper.trans
  apply (mul_le_mul_of_nonneg_left loss (by dsimp [R]; positivity : 0≤(n+1:ℝ)*R^n)).trans_eq
  dsimp [R]
  rw [←Real.exp_nat_mul]
  rw [show (n:ℝ)*(-t*(1-t)*attenuation u)= -(n:ℝ)*t*(1-t)*attenuation u by ring]
  ring

end Shellsort.JK.Spectrum
end