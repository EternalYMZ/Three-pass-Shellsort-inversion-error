import PhysicalClockIntegral

noncomputable section
namespace Shellsort.JK.Spectrum
open MeasureTheory Set Finset Shellsort.JK.Certified Shellsort.JK.Abel Shellsort.JK.Tail
open scoped BigOperators

/-- Integral from zero of x^k (1-x)^d; positive-term recursion on [0,1]. -/
def betaMass : ℕ → ℕ → ℝ → ℝ
  | 0, k, z => z^(k+1)/(k+1)
  | d+1, k, z => (z^(k+1)*(1-z)^(d+1) + (d+1)*betaMass d (k+1) z)/(k+1)

private theorem betaMass_zero (d k : ℕ) : betaMass d k 0=0 := by
  induction d generalizing k with
  | zero => simp [betaMass]
  | succ d ih => simp [betaMass,ih]

theorem betaMass_deriv (d k : ℕ) (z : ℝ) :
    HasDerivAt (betaMass d k) (z^k*(1-z)^d) z := by
  induction d generalizing k with
  | zero =>
    have D := ((hasDerivAt_id z).pow (k+1)).div_const (k+1:ℝ)
    convert D using 1
    · simp [betaMass]
    · simp
      field_simp
  | succ d ih =>
    have A := (hasDerivAt_id z).pow (k+1)
    have B := ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).pow (d+1)
    have H := ((A.mul B).add ((ih (k+1)).const_mul (d+1:ℝ))).div_const (k+1:ℝ)
    convert H using 1
    · rfl
    · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id_eq,mul_one,zero_sub,
        mul_neg,Pi.pow_apply,Pi.sub_apply]
      field_simp
      ring

theorem betaMass_integral (d k : ℕ) (z : ℝ) :
    (∫ t in (0:ℝ)..z, t^k*(1-t)^d)=betaMass d k z := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=betaMass d k)
      (fun t _ => betaMass_deriv d k t) (Continuous.intervalIntegrable (by fun_prop) _ _),
      betaMass_zero,sub_zero]

/-- Primitive of the reflected signed physical cost, computed solely from the rank totals.
Both copies use the same original marked-slot distribution with reversed powers. -/
def rankArea (n h g : ℕ) (z : ℝ) : ℝ :=
  2*psi h g/g*z - (∑ k : Fin (n-1+1),
    (((n-1).choose k.val:ℝ)*coefficient n h g k)*
      (betaMass (n-1-k.val) k.val z + betaMass k.val (n-1-k.val) z))/2

private theorem explicit_profile {n h g : ℕ} (hn : 0<n) (hg : 0<g) (t : ℝ) :
    signedProfile n h g t = 2*psi h g/g -
      (∑ k : Fin (n-1+1), (((n-1).choose k.val:ℝ)*coefficient n h g k)*
        (t^k.val*(1-t)^(n-1-k.val) + t^(n-1-k.val)*(1-t)^k.val))/2 := by
  simp only [signedProfile,thresholdCost_bernstein n h g hn hg,mean,BernQuad.binomialLaw,
    F09Second.countMass,sub_sub_cancel,←sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro k _
  ring

theorem rankArea_integral {n h g : ℕ} (hn : 0<n) (hg : 0<g) (z : ℝ) :
    (∫ t in (0:ℝ)..z, signedProfile n h g t)=rankArea n h g z := by
  have per (c : ℝ) (j k : ℕ) : (∫ t in (0:ℝ)..z, c*(t^j*(1-t)^k+t^k*(1-t)^j)) =
      c*(betaMass k j z+betaMass j k z) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (f:=fun t : ℝ => t^j*(1-t)^k) (g:=fun t : ℝ => t^k*(1-t)^j)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      betaMass_integral,betaMass_integral]
  simp_rw [explicit_profile hn hg]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [per]
  simp [rankArea,mul_comm]

/-- A finite scalar decision suffices for every physical long array. There are
no assumptions on a lower staircase, Fourier approximation, or individual rank signs. -/
theorem actual_strict_from_rankArea {n N g : ℕ} [NeZero g] (hn : 0<n) (hc : (N+1).Coprime g)
    (hg : 25≤g) (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a)
    (margin : (9/250)*(Real.exp (1/2)*uniformConstant N g) < a*rankArea n (N+1) g (knot a 512)) :
    Certified.actualCost n (N+1) g < (n:ℝ)*psi (N+1) g := by
  have step := (abs_le.mp (actual_deficit_from_low_area hn hc hg a ha large)).1
  rw [rankArea_integral hn (by omega)] at step
  have pos : 0 < a*((n*psi (N+1) g-Certified.actualCost n (N+1) g)/((n:ℝ)*g)) := by linarith
  exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity : 0<(n:ℝ)*g)).mp
    (pos_of_mul_pos_right pos (by linarith)))

end Shellsort.JK.Spectrum
end