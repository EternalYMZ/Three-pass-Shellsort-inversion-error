import PhysicalCompactHeat
import PhysicalIntegerBudget
import PhysicalRankArea
noncomputable section
namespace Shellsort.JK.Spectrum
open Shellsort.JK.Abel Shellsort.JK.Tail Shellsort.JK.Certified Shellsort.JK.Truncation MeasureTheory
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qUniform_11_32 : qUniform 10 32 < 1/1000 := by
  rw [iTotal_exact _ _ (by decide)]
  decide +kernel

/-- An absolute error estimate for the actual upper integral at the cutoff
used by the fixed-mesh single-gap certificate. -/
theorem long1132_high {n : ℕ} (hn : 45056≤n) :
    |physicalScale n 10 32 * (∫ t in 280/((n/11:ℕ):ℝ)..(1/2:ℝ), signedProfile n 11 32 t)| ≤
      (33/20)*(1/1000)*(15/194) := by
  let m : ℝ := ((n/11:ℕ):ℝ)
  let a := physicalScale n 10 32
  let z : ℝ := 280/m
  have lower : 4096≤m := by dsimp [m]; exact_mod_cast (show 4096≤n/11 by omega)
  have mp : 0<m := by linarith
  have af : a=m/1024 := by norm_num [a,m,physicalScale]
  have ap : 0<a := by rw [af]; positivity
  have z0 : 0≤z := by dsimp [z]; positivity
  have zs : z≤1/6 := (div_le_iff₀ mp).mpr (by linarith)
  have zz : z≤1/2 := by linarith
  have cut : 1/4≤clock a z := by
    have az : a*z=280/1024 := by rw [af]; dsimp [z]; field_simp
    have zc : z≤3/35 := (div_le_iff₀ mp).mpr (by linarith)
    rw [clock,az]
    linarith
  have bound := physical_area_above_cut (n:=n) (N:=10) (g:=32) (by omega) (by decide)
      (by decide) (by decide) (a:=a) (z:=z) rfl ap z0 zz cut
  have ex : Real.exp (-(194/5)*(clock a z-1/4))≤1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith only [cut]
  have q : (qUniform 10 32:ℝ)≤1/1000 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr qUniform_11_32.le
    push_cast at h
    exact h
  have qp : (0:ℝ)≤qUniform 10 32 := (uniformConstant_nonneg 10 32).trans
    (uniform_le_qUniform (by decide) (by decide) (by decide))
  have gain := mul_le_mul q ex (Real.exp_pos _).le (by norm_num)
  have gain' : (33/20)*(qUniform 10 32:ℝ)*Real.exp (-(194/5)*(clock a z-1/4))≤(33/20)*(1/1000) := by
    linarith only [gain]
  have lp : 0<1/2-z := by linarith
  have den : 0<(194/5)*(1/2-z) := by positivity
  have duration : 1/((194/5)*(1/2-z))≤15/194 := (div_le_iff₀ den).mpr (by linarith)
  exact bound.trans (mul_le_mul gain' ((min_le_right _ _).trans duration)
    (le_min (mul_nonneg ap.le lp.le) (by positivity)) (by norm_num))

/-- The low-area bound here is the remaining interface to the fixed-mesh
certificate. Every tail and normalization factor is discharged in Lean. -/
theorem long1132_strict_of_low {n : ℕ} (hn : 45056≤n)
    (low : (33/20)*(1/1000)*(15/194) <
      physicalScale n 10 32*rankArea n 11 32 (280/((n/11:ℕ):ℝ))) :
    actualCost n 11 32 < (n:ℝ)*psi 11 32 := by
  have hnp : 0<n := by omega
  let z : ℝ := 280/((n/11:ℕ):ℝ)
  let a := physicalScale n 10 32
  have ap : 0<a := by
    have mp : (0:ℝ)<((n/11:ℕ):ℝ) := by exact_mod_cast (show 0<n/11 by omega)
    dsimp [a,physicalScale]; positivity
  have tail := (abs_le.mp (long1132_high hn)).1
  have pos : 0<a*(∫ t in (0:ℝ)..(1/2), signedProfile n 11 32 t) := by
    have c := signedProfile_continuous n 11 32
    rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 z)
        (c.intervalIntegrable z (1/2)),mul_add,rankArea_integral hnp (by decide)]
    linarith only [low,tail]
  rw [actual_half hnp (by decide) (by decide) (by decide)] at pos
  have frac := pos_of_mul_pos_right pos ap.le
  exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity : 0<(n:ℝ)*32)).mp frac)

end Shellsort.JK.Spectrum
end