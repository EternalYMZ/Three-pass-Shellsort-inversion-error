import PhysicalRationalBudget

noncomputable section
namespace Shellsort.JK.Spectrum
open MeasureTheory Set Shellsort.JK.Abel Shellsort.JK.Tail Shellsort.JK.Truncation

/-- Every cut on the rising side above a quarter clock admits this area estimate,
including intermediate chain lengths 1≤a<4. -/
theorem physical_area_above_cut {n N g : ℕ} [NeZero g] (hn : 0<n) (hc : (N+1).Coprime g)
    (hg : 25≤g) (gu : g≤131) {a z : ℝ} (ha : a=physicalScale n N g)
    (ap : 0<a) (z0 : 0≤z) (zh : z≤1/2) (cut : 1/4≤clock a z) :
    |a*(∫ t in z..(1/2:ℝ), signedProfile n (N+1) g t)| ≤
      ((33/20)*(qUniform N g:ℝ)*Real.exp (-(194/5)*(clock a z-1/4))) *
        min (a*(1/2-z)) (1/((194/5)*(1/2-z))) := by
  let k : ℝ := 194/5
  let L : ℝ := 1/2-z
  let C : ℝ := (33/20)*(qUniform N g:ℝ)*Real.exp (-k*(clock a z-1/4))
  have ur := uniform_le_qUniform hg gu hc
  have up := uniformConstant_nonneg N g
  have uq := up.trans ur
  have c0 : 0≤C := by dsimp [C]; positivity
  by_cases ze : z=1/2
  · subst z
    simp
  have lp : 0<L := sub_pos.mpr (lt_of_le_of_ne zh ze)
  have kp : 0<k := by norm_num [k]
  let b := k*a*L
  have bp : 0<b := by dsimp [b]; positivity
  let E := fun t : ℝ => Real.exp (-b*(t-z))
  let F := signedProfile n (N+1) g
  have cf : Continuous F := signedProfile_continuous ..
  have ce : Continuous E := by dsimp [E]; fun_prop
  have point (t : ℝ) (ht : t∈Icc z (1/2)) : |F t| ≤ C*E t := by
    have high := cut.trans (clock_mono_left ap.le ht.1 ht.2)
    have unit : t∈Icc (0:ℝ) 1 := ⟨z0.trans ht.1,by linarith [ht.2]⟩
    have actual := actual_physical_clock_abs hn hc hg t unit
      (by rw [←ha]; simpa only [clock,mul_assoc] using high)
    have old : |F t|≤Real.exp (1/2)*uniformConstant N g*Real.exp (-k*(clock a t-1/4)) := by
      simpa only [F,k,clock,mul_assoc,ha] using actual
    have split := clock_sub a z t
    have df := mul_le_mul_of_nonneg_left (show L≤1-t-z by dsimp [L]; linarith [ht.2])
      (mul_nonneg ap.le (sub_nonneg.mpr ht.1))
    have dd := mul_le_mul_of_nonneg_left (df.trans_eq split.symm) kp.le
    have expb : Real.exp (-k*(clock a t-1/4)) ≤ Real.exp (-k*(clock a z-1/4))*E t := by
      dsimp [E,b]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linear_combination dd
    apply old.trans
    dsimp only [C]
    rw [mul_assoc ((33/20)*(qUniform N g:ℝ))]
    exact mul_le_mul (mul_le_mul half_exp_small ur up (by norm_num)) expb (Real.exp_pos _).le
      (mul_nonneg (by norm_num) uq)
  have major := intervalIntegral.integral_mono_on (μ:=volume) zh (cf.abs.intervalIntegrable z (1/2))
    ((continuous_const.mul ce).intervalIntegrable z (1/2)) point
  change (∫ t in z..(1/2:ℝ), |F t|) ≤ (∫ t in z..(1/2:ℝ), C*E t) at major
  rw [intervalIntegral.integral_const_mul] at major
  have triangle : |∫ t in z..(1/2:ℝ), F t| ≤ ∫ t in z..(1/2:ℝ), |F t| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm zh (f:=F)
  have first : (∫ t in z..(1/2:ℝ), E t)≤L := by
    have cmp : (∫ t in z..(1/2:ℝ), E t) ≤ ∫ _t in z..(1/2:ℝ), (1:ℝ) := by
      apply intervalIntegral.integral_mono_on zh (ce.intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith : -b≤0) (sub_nonneg.mpr ht.1))
    simpa [L] using cmp
  have linear := mul_le_mul_of_nonneg_left (near_exp (z:=z) (u:=(1/2:ℝ)) bp) ap.le
  have id : a*(1/b) = 1/(k*L) := by dsimp [b]; field_simp
  rw [id] at linear
  change |a*(∫ t in z..(1/2:ℝ), F t)| ≤ C*min (a*L) (1/(k*L))
  rw [abs_mul,abs_of_pos ap]
  calc
    _ ≤ a*(C*(∫ t in z..(1/2:ℝ), E t)) := mul_le_mul_of_nonneg_left (triangle.trans major) ap.le
    _ = C*(a*(∫ t in z..(1/2:ℝ), E t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (mul_le_mul_of_nonneg_left first ap.le) linear) c0

end Shellsort.JK.Spectrum
end