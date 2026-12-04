import FixedDivisorRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real MeasureTheory
open scoped BigOperators

private theorem W_increasing : MonotoneOn W (Set.Ici 0) := by
  let f := fun k (z : ℝ) => exp (-4*π^2*((k:ℝ)+1)^2*z)/((k:ℝ)+1)^2
  have hs (z : ℝ) (pos : 0≤z) : Summable (fun k : ℕ => f k z) := by
    apply Summable.of_norm_bounded weight_sum.summable;intro k
    dsimp [f,weight]; rw [abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _);apply exp_le_one_iff.mpr
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg π) (sq_nonneg ((k:ℝ)+1))) pos]
  intro a ha b hb ab
  change 1/12-1/(2*π^2)*(∑' k : ℕ,f k a) ≤ 1/12-1/(2*π^2)*(∑' k : ℕ,f k b)
  apply sub_le_sub_left _ _;apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (hs b hb).tsum_le_tsum _ (hs a ha)
  intro k;dsimp [f];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg π) (sq_nonneg ((k:ℝ)+1))) (sub_nonneg.mpr ab)]

private theorem integral_cross {y : ℝ} (hy : 0≤y) :
    IntervalIntegrable (fun t => sqrt (y*v t+W (y*v t))) volume 0 1 := by
  have vcon : Continuous (fun t => y*v t) := by dsimp [v]; fun_prop
  apply ContinuousOn.intervalIntegrable;rw [Set.uIcc_of_le zero_le_one]
  have map : Set.MapsTo (fun t => y*v t) (Set.Icc 0 1) (Set.Ici 0) :=
    fun t ht => mul_nonneg hy (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  exact (vcon.continuousOn.add (W_continuousOn.comp vcon.continuousOn map)).sqrt

private theorem L_upper {y M : ℝ} (y0 : 0≤y) (yM : y≤M) : L y≤sqrt (M+1)/sqrt π := by
  unfold L
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have b := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one : (0:ℝ)≤1) (integral_cross y0)
    (intervalIntegrable_const (c:=sqrt (M+1))) (fun t ht => show sqrt (y*v t+W (y*v t))≤sqrt (M+1) from by
      apply sqrt_le_sqrt
      have vt : v t≤1 := by dsimp [v];nlinarith only [sq_nonneg (t-1/2)]
      have w : W (y*v t)≤1/12 := by unfold W;apply sub_le_self;positivity
      linarith only [w,mul_le_of_le_one_right y0 vt,yM])
  simpa using b

theorem profiles_increasing {x y : ℝ} (x0 : 0≤x) (xy : x≤y) : J x≤J y ∧ L x≤L y := by
  have y0 := x0.trans xy
  have xr := phase_profile_integrable x0
  have yr := phase_profile_integrable y0
  constructor
  · unfold J
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply intervalIntegral.integral_mono_on zero_le_one xr.2 yr.2
    intro t ht;apply intervalIntegral.integral_mono_on zero_le_one (xr.1 t ht) (yr.1 t ht)
    intro z _
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    exact sqrt_le_sqrt (V_heat_monotone z (mul_nonneg x0 v0) (mul_nonneg y0 v0) (mul_le_mul_of_nonneg_right xy v0))
  · unfold L;apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply intervalIntegral.integral_mono_on zero_le_one (integral_cross x0) (integral_cross y0)
    intro t ht
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hxy := mul_le_mul_of_nonneg_right xy v0
    exact sqrt_le_sqrt (add_le_add hxy (W_increasing (mul_nonneg x0 v0) (mul_nonneg y0 v0) hxy))

private theorem profiles_scale {x y : ℝ} (xp : 0<x) (xy : x≤y) :
    (x/y)*J y≤J x ∧ (x/y)*L y≤L x := by
  have yp := xp.trans_le xy
  let θ := x/y
  have t0 : 0≤θ := div_nonneg xp.le yp.le
  have t1 : θ≤1 := (div_le_one yp).mpr xy
  have ty : θ*y=x := div_mul_cancel₀ _ yp.ne'
  constructor
  · have e := J_concave.2 (show y∈Set.Ici 0 from yp.le) (show (0:ℝ)∈Set.Ici 0 by simp)
      t0 (sub_nonneg.mpr t1) (show θ+(1-θ)=1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,ty] at e
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t1) (J_nonneg 0))).trans e
  · change θ*L y≤L x
    unfold L;rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ((integral_cross yp.le).const_mul _) (integral_cross xp.le)
    intro t ht
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have k0 : 0≤y*v t := mul_nonneg yp.le v0
    have w0 := W_nonneg k0
    have w := W_scale t0 t1 k0
    rw [←mul_assoc,ty] at w
    have ds : θ*(y*v t+W (y*v t))≤x*v t+W (x*v t) := by rw [mul_add,←mul_assoc,ty];exact add_le_add le_rfl w
    have r := sqrt_le_sqrt ds
    rw [sqrt_mul t0] at r
    exact (mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1)])) (sqrt_nonneg _)).trans r

/-- Explicit local Lipschitz constant for the combined physical heat integral. -/
def clockConstant (d : ℕ) (l M : ℝ) := ((π/8)/sqrt (2*π)+((d:ℝ)-1)*(sqrt (M+1)/sqrt π))/l

theorem heat_clock_lipschitz {d : ℕ} (dp : 0<d) {l M x y : ℝ} (lp : 0<l)
    (lx : l≤x) (xy : x≤y) (yM : y≤M) :
    |(J y+((d:ℝ)-1)*L y)-(J x+((d:ℝ)-1)*L x)| ≤ clockConstant d l M*(y-x) := by
  let f := fun z => J z+((d:ℝ)-1)*L z
  let U := (π/8)/sqrt (2*π)+((d:ℝ)-1)*(sqrt (M+1)/sqrt π)
  have d0 : 0≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have xp := lp.trans_le lx
  have yp := xp.trans_le xy
  have mono := profiles_increasing xp.le xy
  have sc := profiles_scale xp xy
  have m : f x≤f y := add_le_add mono.1 (mul_le_mul_of_nonneg_left mono.2 d0)
  have s : (x/y)*f y≤f x := by
    dsimp [f];rw [mul_add,mul_left_comm (x/y)];exact add_le_add sc.1 (mul_le_mul_of_nonneg_left sc.2 d0)
  have ui : f y≤U := add_le_add (J_universal_upper yp.le) (mul_le_mul_of_nonneg_left (L_upper yp.le yM) d0)
  have u0 : 0≤U := by dsimp [U];positivity
  change |f y-f x| ≤ U/l*(y-x)
  rw [abs_of_nonneg (sub_nonneg.mpr m)]
  have ratio : 0≤(y-x)/y := div_nonneg (sub_nonneg.mpr xy) yp.le
  calc
    f y-f x ≤ (y-x)/y*f y := by
      rw [sub_div,div_self yp.ne',sub_mul,one_mul];linarith only [s]
    _ ≤ (y-x)/y*U := mul_le_mul_of_nonneg_left ui ratio
    _ ≤ (y-x)/l*U := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sub_nonneg.mpr xy) lp (lx.trans xy)) u0
    _ = _ := by ring

theorem floor_heat_clock {n h g : ℕ} (hp : 0<h) (_gp : 0<g) :
    let x := ((n/h:ℕ):ℝ)/g^2
    let y := (n:ℝ)/h/g^2
    x≤y ∧ y≤((n/h+1:ℕ):ℝ)/g^2 ∧ y-x≤1/(g:ℝ)^2 := by
  have hpos : (0:ℝ)<h := by exact_mod_cast hp
  have a : ((n/h:ℕ):ℝ)≤(n:ℝ)/h := (le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self n h)
  have b : (n:ℝ)/h<((n/h+1:ℕ):ℝ) := (div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ n hp)
  have l := div_le_div_of_nonneg_right a (sq_nonneg (g:ℝ))
  have u := div_le_div_of_nonneg_right b.le (sq_nonneg (g:ℝ))
  refine ⟨l,u,?_⟩
  rw [←sub_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  push_cast at b;linarith

end Shellsort.F09.Rate
end