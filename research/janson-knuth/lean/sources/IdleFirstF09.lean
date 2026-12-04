import IdleFirstRms
import Shellsort.F09SecondLimit

noncomputable section
namespace Shellsort.JK

private theorem central_lower (m : ℕ) :
    ((4:ℝ)^m)^2 ≤ (4*(m:ℝ)+1)*(m.centralBinom:ℝ)^2 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have step : ((m:ℝ)+1)*((m+1).centralBinom:ℝ) =
        2*(2*(m:ℝ)+1)*(m.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have w := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 16*((m:ℝ)+1)^2 by positivity)
    rw [pow_succ, Nat.cast_succ]
    apply le_of_mul_le_mul_right (a:=((m:ℝ)+1)^2) _ (by positivity)
    calc
      _ ≤ 16*((m:ℝ)+1)^2*((4*(m:ℝ)+1)*(m.centralBinom:ℝ)^2) := by
        linear_combination (norm := ring_nf) w
        exact le_rfl
      _ ≤ (4*((m:ℝ)+1)+1)*(2*(2*(m:ℝ)+1)*(m.centralBinom:ℝ))^2 := by
        nlinarith only [sq_nonneg (m.centralBinom:ℝ)]
      _ = _ := by rw [← step]; ring

theorem integrated_difference_le_sqrt (m : ℕ) :
    F09Second.integratedDifference m ≤ Real.sqrt m/2 := by
  rw [F09Second.integratedDifference_exact]
  have c : (0:ℝ)<m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
  apply (div_le_iff₀ (by positivity)).mpr
  have ms := Real.sq_sqrt (show (0:ℝ)≤m by positivity)
  have lc := central_lower m
  have pre := mul_le_mul_of_nonneg_left lc (show (0:ℝ)≤m by positivity)
  have cmp : (m:ℝ)*4^m ≤ Real.sqrt m*((2*(m:ℝ)+1)*(m.centralBinom:ℝ)) := by
    have a : Real.sqrt m*4^m ≤ (2*(m:ℝ)+1)*(m.centralBinom:ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, ms]
      nlinarith only [pre, sq_nonneg (m.centralBinom:ℝ),
        mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (sq_nonneg (m.centralBinom:ℝ))]
    calc
      (m:ℝ)*4^m = Real.sqrt m*(Real.sqrt m*4^m) := by rw [← mul_assoc, ← sq, ms]
      _ ≤ _ := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)
  linarith only [cmp]

/-- The actual remaining one-pass cost when the first gap is idle, using
the finite F09 executed-cost bound and a uniform central-binomial estimate. -/
theorem idle_first_f09_bound {n h g : ℕ} (idle : n≤h) (hg : 0<g) :
    meanLast n h g ≤ n*(g*Real.sqrt (n/g:ℕ)/4 + 2*g) := by
  unfold meanLast
  simp_rw [gapSort_idle idle]
  have upper := (F09Second.uniform_second_bounds n g 1 hg (by decide) (by omega)).2
  simp only [Nat.cast_one,div_one] at upper
  apply upper.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n))
  have e := mul_le_mul_of_nonneg_left (integrated_difference_le_sqrt (n/g))
    (Nat.cast_nonneg g (α:=ℝ))
  linarith only [e]

/-- For each g≥17 the entire idle-first range is certified once the
first gap exceeds the explicit threshold (64g/(g−16))². -/
theorem idle_first_f09_sign {n h g : ℕ} (idle : n≤h) (hg : 17≤g) (hh : 32≤h)
    (scale : (64*g)^2 ≤ (g-16)^2*h) : meanLast n h g ≤ n*psi h g := by
  have pr : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have pos : (16:ℝ)≤g := by exact_mod_cast (show 16≤g by omega)
  have sc : (64*(g:ℝ))^2 ≤ ((g:ℝ)-16)^2*h := by
    have s : (64*(g:ℝ))^2 ≤ ((g-16:ℕ):ℝ)^2*h := by exact_mod_cast scale
    simpa only [Nat.cast_sub (show 16≤g by omega),Nat.cast_ofNat] using s
  have hr := Real.sq_sqrt (show (0:ℝ)≤h by positivity)
  have qr := Real.sq_sqrt (show (0:ℝ)≤(n/g:ℕ) by positivity)
  have qg : ((n/g:ℕ):ℝ)*g ≤ h := by
    exact_mod_cast (Nat.div_mul_le_self n g).trans idle
  have up : 64*(g:ℝ) ≤ ((g:ℝ)-16)*Real.sqrt h := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (sub_nonneg.mpr pos) (Real.sqrt_nonneg _))).mp
    simpa only [mul_pow,hr] using sc
  have d : 8*(g:ℝ)*Real.sqrt (n/g:ℕ) ≤ ((g:ℝ)+16)*Real.sqrt h := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have saved := mul_le_mul_of_nonneg_left qg (show 0≤64*(g:ℝ) by positivity)
    have slack := mul_nonneg (sq_nonneg ((g:ℝ)-16)) (Nat.cast_nonneg h (α:=ℝ))
    simp only [mul_pow,qr,hr]
    nlinarith only [saved,slack]
  apply (idle_first_f09_bound idle (by omega : 0<g)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply le_trans _ (psi_sixteenth hh (by omega))
  linarith only [d,up]

end Shellsort.JK
