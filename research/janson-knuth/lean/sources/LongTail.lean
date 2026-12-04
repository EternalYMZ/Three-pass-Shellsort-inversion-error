import TruncatedClock
import Mathlib.Analysis.Complex.Exponential

/-! Two rational constants suffice for the low cells and the exponential
tail of every compact-endgame pair, at every real scale a >= 4. -/
noncomputable section
namespace Shellsort.JK.Tail
open MeasureTheory Set Shellsort.JK.Truncation

theorem clock_sub (a s t : ℝ) : clock a t-clock a s = a*(t-s)*(1-t-s) := by
  unfold clock
  ring

theorem clock_mono_left {a s t : ℝ} (ha : 0 ≤ a) (hst : s ≤ t) (ht : t ≤ 1/2) :
    clock a s ≤ clock a t := by
  apply sub_nonneg.mp
  rw [clock_sub]
  exact mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hst)) (by linarith)

theorem low_clock_location {a z : ℝ} (ha : 4 ≤ a) (hz : z ≤ 1/2) (low : clock a z ≤ 1/4) :
    z ≤ 1/14 := by
  by_contra! large
  have ep := clock_mono_left (by linarith : 0 ≤ a) large.le hz
  unfold clock at ep low
  linarith

theorem low_width_bounds {a s t : ℝ} (ha : 4 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1/2) (low : clock a t ≤ 1/4) :
    clock a t-clock a s ≤ a*(t-s) ∧ a*(t-s) ≤ (7/6)*(clock a t-clock a s) := by
  have cap := low_clock_location ha ht low
  have gap : 0 ≤ a*(t-s) := mul_nonneg (by linarith) (sub_nonneg.mpr hst)
  rw [clock_sub]
  constructor
  · simpa using mul_le_mul_of_nonneg_left (show 1-t-s ≤ 1 by linarith) gap
  · have near := mul_le_mul_of_nonneg_left (show (6:ℝ)/7 ≤ 1-t-s by linarith) gap
    linarith only [near]

private theorem exp_291 : (1250:ℝ) ≤ Real.exp (291/40) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 291/40) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

/-- The exponential remaining after t=1/8 has a bound independent of the large scale. -/
theorem far_exp {a k : ℝ} (ha : 4≤a) (hk : 194/5≤k) :
    a/2*Real.exp (-k*(7*a/64-1/4)) ≤ 1/625 := by
  let v := a/4-1
  have v0 : 0 ≤ v := by dsimp [v]; linarith
  have base : (291:ℝ)/40 + v ≤ k*(7*a/64-1/4) := by
    have turn := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 7*a/64-1/4)
    dsimp [v]
    linarith
  have lower := (mul_le_mul exp_291 (Real.add_one_le_exp v) (by linarith) (Real.exp_pos _).le)
  rw [← Real.exp_add] at lower
  have est := lower.trans (Real.exp_le_exp.mpr base)
  rw [neg_mul,Real.exp_neg]
  change a/2 / Real.exp (k*(7*a/64-1/4)) ≤ 1/625
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  dsimp [v] at est
  linarith

theorem near_exp {b z u : ℝ} (hb : 0<b) :
    (∫ t in z..u, Real.exp (-b*(t-z))) ≤ 1/b := by
  let f := fun t : ℝ => Real.exp (-b*(t-z))/(-b)
  have deriv (x : ℝ) : HasDerivAt f (Real.exp (-b*(x-z))) x := by
    have lin : HasDerivAt (fun t : ℝ => -b*(t-z)) (-b) x := by
      convert ((hasDerivAt_id x).sub_const z).const_mul (-b) using 1 <;> simp
    have D := lin.exp.div_const (-b)
    simpa [f,ne_of_gt hb] using D
  have integr : Continuous (fun t : ℝ => Real.exp (-b*(t-z))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun x _ => deriv x) (integr.intervalIntegrable _ _)]
  dsimp [f]
  simp only [sub_self, mul_zero, Real.exp_zero, div_neg,sub_neg_eq_add]
  have rem := div_nonneg (Real.exp_pos (-b*(u-z))).le hb.le
  linarith

/-- Only the true exponential envelope above x=1/4 is used. The left-hand side
is its complete one-sided integral times a, for every (possibly noninteger) a. -/
theorem upper_tail_mass {a k z : ℝ} (ha : 4≤a) (hk : 194/5≤k) (hz : z≤1/2)
    (cut : clock a z=1/4) :
    a*(∫ t in z..(1/2:ℝ), Real.exp (-k*(clock a t-1/4))) ≤ 9/250 := by
  have ap : 0<a := by linarith
  have kp : 0<k := by linarith
  have small := low_clock_location ha hz cut.le
  have zu : z ≤ 1/8 := by linarith
  let E := fun t => Real.exp (-k*(clock a t-1/4))
  let b := k*a*(3/4)
  have bp : 0<b := by dsimp [b]; positivity
  have cont : Continuous E := by dsimp [E,clock]; fun_prop
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cont.intervalIntegrable z (1/8))
      (cont.intervalIntegrable (1/8) (1/2))
  have early : (∫ t in z..(1/8:ℝ), E t) ≤ 1/b := by
    apply le_trans _ (near_exp (z:=z) (u:=1/8) bp)
    apply intervalIntegral.integral_mono_on zu (cont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t tr
    apply Real.exp_le_exp.mpr
    have diff := clock_sub a z t
    rw [cut] at diff
    have df := mul_le_mul_of_nonneg_left (show (3:ℝ)/4 ≤ 1-t-z by linarith [tr.2])
      (mul_nonneg ap.le (sub_nonneg.mpr tr.1))
    dsimp [b]
    nlinarith only [mul_le_mul_of_nonneg_left (df.trans_eq diff.symm) kp.le]
  have far : (∫ t in (1/8:ℝ)..(1/2:ℝ), E t) ≤
      (1/2:ℝ)*Real.exp (-k*(7*a/64-1/4)) := by
    let M := Real.exp (-k*(7*a/64-1/4))
    have cmp : (∫ t in (1/8:ℝ)..(1/2:ℝ), E t) ≤ ∫ _t in (1/8:ℝ)..(1/2:ℝ), M := by
      apply intervalIntegral.integral_mono_on (by norm_num) (cont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro t tr
      apply Real.exp_le_exp.mpr
      have step := clock_mono_left ap.le tr.1 tr.2
      have eq : clock a (1/8) = 7*a/64 := by unfold clock; ring
      rw [eq] at step
      exact mul_le_mul_of_nonpos_left (sub_le_sub_right step _) (by linarith)
    rw [intervalIntegral.integral_const,smul_eq_mul] at cmp
    have mp : 0 ≤ M := (Real.exp_pos _).le
    change _ ≤ 1/2*M
    linarith
  change a*(∫ t in z..(1/2:ℝ), E t) ≤ _
  rw [← split, mul_add]
  have e := mul_le_mul_of_nonneg_left early ap.le
  have f := mul_le_mul_of_nonneg_left far ap.le
  have eb : a*(1/b) = 4/(3*k) := by dsimp [b]; field_simp
  rw [eb] at e
  have bound : (4:ℝ)/(3*k) ≤ 10/291 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [e.trans bound,f,far_exp ha hk]

end Shellsort.JK.Tail
end
