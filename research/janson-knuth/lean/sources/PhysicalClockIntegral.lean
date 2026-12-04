import PhysicalClock
import TailIntegral

noncomputable section
namespace Shellsort.JK.Spectrum
open MeasureTheory Set Finset Shellsort.JK.Abel Shellsort.JK.Tail Shellsort.JK.Truncation
open scoped BigOperators
variable {n N g : ℕ} [NeZero g]

theorem uniformConstant_nonneg (N g : ℕ) [NeZero g] : 0 ≤ uniformConstant N g := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro ell _
  have owner0 : 0 ≤ ownerConstant N g ell 0 := by unfold ownerConstant; positivity
  exact owner0.trans (le_sup' (ownerConstant N g ell) (mem_univ 0))

/-- The high-clock part of the actual signed area, including all source remainders,
is controlled by a scalar depending only on the two gaps. -/
theorem actual_high_area (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) :
    |a*(∫ t in knot a 512..(1/2:ℝ), signedProfile n (N+1) g t)| ≤
      (9/250)*(Real.exp (1/2)*uniformConstant N g) := by
  let z := knot a 512
  let F := signedProfile n (N+1) g
  let C := Real.exp (1/2)*uniformConstant N g
  let E := fun t => Real.exp (-((194:ℝ)/5)*(clock a t-1/4))
  have C0 : 0≤C := mul_nonneg (Real.exp_pos _).le (uniformConstant_nonneg _ _)
  have zc := knot_clock (a:=a) large (le_refl 512)
  have cut : clock a z=1/4 := by dsimp only [z]; rw [zc.2.2]; norm_num
  have ap : 0≤a := by linarith
  have point (t : ℝ) (ht : t∈Icc z (1/2)) : |F t| ≤ C*E t := by
    have high := clock_mono_left ap ht.1 ht.2
    rw [cut] at high
    have unit : t∈Icc (0:ℝ) 1 := ⟨zc.1.trans ht.1,by linarith [ht.2]⟩
    have H := actual_physical_clock_abs hn hc hg t unit (by rw [←ha]; simpa only [clock,mul_assoc] using high)
    simpa only [F,C,E,clock,mul_assoc,ha] using H
  have cf : Continuous F := signedProfile_continuous .. 
  have ce : Continuous E := by dsimp [E,clock]; fun_prop
  have major := intervalIntegral.integral_mono_on (μ:=volume) zc.2.1
      (cf.abs.intervalIntegrable z (1/2)) ((continuous_const.mul ce).intervalIntegrable z (1/2)) point
  change (∫ t in z..(1/2:ℝ), |F t|) ≤ (∫ t in z..(1/2:ℝ), C*E t) at major
  rw [intervalIntegral.integral_const_mul] at major
  have triangle : |∫ t in z..(1/2:ℝ), F t| ≤ ∫ t in z..(1/2:ℝ), |F t| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm zc.2.1 (f:=F)
  have H := mul_le_mul_of_nonneg_left (triangle.trans major) ap
  have mass : a*(∫ t in z..(1/2:ℝ), E t)≤9/250 := upper_tail_mass large (le_refl ((194:ℝ)/5)) zc.2.1 cut
  have budget := mul_le_mul_of_nonneg_left mass C0
  change |a*(∫ t in z..(1/2:ℝ), F t)|≤(9/250)*C
  rw [abs_mul,abs_of_nonneg ap]
  linarith only [H,budget,mul_left_comm a C (∫ t in z..(1/2:ℝ), E t),mul_comm C (9/250)]

/-- A two-sided approximation to the actual executed deficit. The retained lower
clock integral uses the original source length m, including its marked slot. -/
theorem actual_deficit_from_low_area (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) :
    |a*((n*psi (N+1) g-Certified.actualCost n (N+1) g)/((n:ℝ)*g)) -
      a*(∫ t in (0:ℝ)..knot a 512, signedProfile n (N+1) g t)| ≤
      (9/250)*(Real.exp (1/2)*uniformConstant N g) := by
  have cf := signedProfile_continuous n (N+1) g
  rw [←actual_half hn (Nat.succ_pos _) (by omega) hc, ← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 (knot a 512)) (cf.intervalIntegrable (knot a 512) (1/2)), mul_add,add_sub_cancel_left]
  exact actual_high_area hn hc hg a ha large


/-- Replace every high-clock physical envelope obligation by one finite gap-only
quantity. Only the low cells still require an estimate of the physical law.
The rational score can use all the surplus of the low cells. -/
theorem actual_strict_from_low_cells (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) (q : List ℤ) (len : q.length=512)
    (D : ℝ) (Dp : 0<D)
    (cells : ∀ (j : ℕ) (hj : j<q.length), ∀ t ∈ Icc (knot a j) (knot a (j+1)),
      (q[j]:ℝ) ≤ D*signedProfile n (N+1) g t)
    (surplus : (1500*2048:ℝ)*D*((9/250)*(Real.exp (1/2)*uniformConstant N g)) < (listPrice q:ℝ)) :
    Certified.actualCost n (N+1) g < (n:ℝ)*psi (N+1) g := by
  have cf := signedProfile_continuous n (N+1) g
  have low := prefix_integral large q 0 (by omega) (fun t => D*signedProfile n (N+1) g t)
    (continuous_const.mul cf) (by simpa using cells)
  rw [Nat.zero_add,len,knot_zero,intervalIntegral.integral_const_mul] at low
  let F := signedProfile n (N+1) g
  let I := ∫ t in (0:ℝ)..knot a 512, F t
  let r := (9/250)*(Real.exp (1/2)*uniformConstant N g)
  change (listPrice q:ℝ) ≤ (1500*2048)*a*(D*I) at low
  change (1500*2048:ℝ)*D*r < (listPrice q:ℝ) at surplus
  have enough : r < a*I := by
    apply lt_of_mul_lt_mul_left (a:=(1500*2048:ℝ)*D) _ (by positivity)
    convert surplus.trans_le low using 1; ring
  have hi := (abs_le.mp (actual_deficit_from_low_area hn hc hg a ha large)).1
  change -r ≤ a*((n*psi (N+1) g-Certified.actualCost n (N+1) g)/((n:ℝ)*g)) - a*I at hi
  have good : 0 < a*((n*psi (N+1) g-Certified.actualCost n (N+1) g)/((n:ℝ)*g)) := by linarith
  have divpos := pos_of_mul_pos_right good (by linarith : 0≤a)
  have denominator : 0 < (n:ℝ)*g := by positivity
  exact sub_pos.mp ((div_pos_iff_of_pos_right denominator).mp divpos)

end Shellsort.JK.Spectrum
end