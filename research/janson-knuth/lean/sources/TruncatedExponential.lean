import ArcModeIntegral

noncomputable section
namespace Shellsort.JK
open Real MeasureTheory
open scoped Topology

/-- Both endpoint layers of a truncated exponential contribute logarithmically
in the amplitude, even when the layers overlap. -/
theorem integral_capped_exponential {U c : ℝ} (hU : 1≤U) (hc : 0<c) :
    (∫ t in (0:ℝ)..1, min 1 (U*exp (-4*c*t*(1-t)))) ≤ (1+log U)/c := by
  let f := fun t : ℝ => min 1 (U*exp (-4*c*t*(1-t)))
  have cf : Continuous f := by dsimp [f]; fun_prop
  have up : 0<U := by linarith
  have lp := log_nonneg hU
  let a := log U/(2*c)
  have a0 : 0≤a := div_nonneg lp (by positivity)
  have qa : (2*c)*a=log U := by dsimp [a]; field_simp
  have half : (∫ t in (0:ℝ)..1/2, f t) ≤ (1+log U)/(2*c) := by
    by_cases big : 1/2≤a
    · have le := intervalIntegral.integral_mono_on (f:=f) (g:=fun _ => (1:ℝ)) (by norm_num : (0:ℝ)≤1/2)
        (cf.intervalIntegrable 0 (1/2) (μ:=volume)) intervalIntegrable_const
        (fun t _ => min_le_left (1:ℝ) (U*exp (-4*c*t*(1-t))))
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at le
      exact le.trans (big.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    · have ah := (lt_of_not_ge big).le
      have low := intervalIntegral.integral_mono_on (f:=f) (g:=fun _ => (1:ℝ)) a0
        (cf.intervalIntegrable 0 a (μ:=volume)) intervalIntegrable_const
        (fun t _ => min_le_left (1:ℝ) (U*exp (-4*c*t*(1-t))))
      simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at low
      let e := fun t : ℝ => exp ((-2*c)*t)
      have ce : Continuous (fun t => U*e t) := by dsimp [e]; fun_prop
      have high := intervalIntegral.integral_mono_on ah (cf.intervalIntegrable a (1/2) (μ:=volume))
        (ce.intervalIntegrable a (1/2)) (fun t ht => by
          apply (min_le_right _ _).trans
          apply mul_le_mul_of_nonneg_left _ up.le
          apply exp_le_exp.mpr
          have d := mul_nonneg (mul_nonneg hc.le (a0.trans ht.1)) (show 0≤1/2-t by linarith [ht.2])
          nlinarith only [d])
      rw [intervalIntegral.integral_const_mul] at high
      have expa : U*e a=1 := by
        dsimp [e]
        rw [show (-2*c)*a= -log U by linarith only [qa],exp_neg,exp_log up,mul_inv_cancel₀ up.ne']
      have changevar := intervalIntegral.smul_integral_comp_mul_left (a:=a) (b:=(1:ℝ)/2) exp (-2*c)
      simp only [smul_eq_mul,integral_exp] at changevar
      change (-2*c)*(∫ t in a..1/2, e t)=e (1/2)-e a at changevar
      have pay : (∫ t in a..1/2, f t) ≤ 1/(2*c) := by
        apply (le_div_iff₀ (by positivity)).mpr
        have had := mul_le_mul_of_nonneg_right high (show 0≤2*c by positivity)
        have z := congrArg (fun z : ℝ => U*z) changevar
        nlinarith only [had,z,expa,mul_nonneg up.le (show 0≤e (1/2) from (exp_pos _).le)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (μ:=volume) 0 a)
        (cf.intervalIntegrable a (1/2))]
      exact (add_le_add low pay).trans_eq (by dsimp [a]; ring)
  have sym := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1/2) f 1
  have flip : (fun t => f (1-t))=f := by
    funext t; dsimp [f]
    rw [show -4*c*(1-t)*(1-(1-t))= -4*c*t*(1-t) by ring]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero,flip] at sym
  have both := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (μ:=volume) 0 (1/2)) (cf.intervalIntegrable (1/2) 1)
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [← both, ← sym]
  exact (add_le_add half half).trans_eq (by ring)

end Shellsort.JK
