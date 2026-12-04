import SignedFourierTail
import ShallowSign
import TruncatedExponential

noncomputable section
namespace Shellsort.JK
open Finset Real FirstError
open scoped BigOperators

private theorem integrated_log_sources {N n : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n)
    (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) (B : ℝ) (hB : 1≤B) (hm : 0<n/(N+1)) :
    let H : ℝ := N+1
    let m : ℝ := (n/(N+1):ℕ)
    let b := 1/(B^2*(m+1))
    observedArc (N+1) g ell i - referenceArc (N+1) g ell ≤
      b*(sqrt H/B+3-referenceArc (N+1) g ell) + 6*(g:ℝ)^2*(1+log ((g:ℝ)*sqrt (sqrt H)))/m := by
  let H : ℝ := N+1
  let m : ℝ := (n/(N+1):ℕ)
  let x := sqrt (sqrt H)
  let b := 1/(B^2*(m+1))
  let c := m/(2*(g:ℝ)^2)
  let D := deviation N g ell i
  let R := referenceArc (N+1) g ell
  let U := (g:ℝ)*x
  let E := fun t : ℝ => 3*min 1 (U*exp (-4*c*t*(1-t)))
  have mp : 0<m := by dsimp [m]; exact_mod_cast hm
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have Bp : 0<B := by linarith
  have x0 : 0≤x := sqrt_nonneg _
  have x1 : 1≤x := by
    dsimp [x,H]; exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg N (α:=ℝ)]))
  have U1 : 1≤U := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) x1
  have cp : 0<c := by dsimp [c]; positivity
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤1 := (div_le_one (by positivity : 0<B^2*(m+1))).mpr
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (by linarith))
  have lo (t : ℝ) (ht : t∈Set.Icc 0 b) : D t ≤ sqrt H/B+3-R := by
    have d := (shallow_deviation_bounds hN g ell i t ⟨ht.1,ht.2.trans b1⟩ hg hc hl).2
    have rad : sqrt ((N:ℝ)*(m+1)*t) ≤ sqrt H/B := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by dsimp [H]; positivity)).mp
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith)) ht.1),
        div_pow,Real.sq_sqrt (by dsimp [H]; positivity)]
      apply (le_div_iff₀ (sq_pos_of_pos Bp)).mpr
      have cap := (le_div_iff₀ (by positivity : 0<B^2*(m+1))).mp ht.2
      have up := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N (α:=ℝ))
      dsimp [H]; nlinarith only [up]
    linarith only [d,rad]
  have int (a c : ℝ) := (continuous_deviation N g ell i).intervalIntegrable a c (μ:=MeasureTheory.volume)
  have cont : Continuous E := by dsimp [E]; fun_prop
  have left := intervalIntegral.integral_mono_on b0 (int 0 b) intervalIntegrable_const lo
  have right := intervalIntegral.integral_mono_on b1 (int b 1) (cont.intervalIntegrable _ _) (fun t ht => by
    let d := deviation N g ell i t
    have capped : d≤3 := (shallow_deviation_bounds hN g ell i t ⟨b0.trans ht.1,ht.2⟩ hg hc hl).1
    have dec := signed_fourier_tail hN g ell i t ⟨b0.trans ht.1,ht.2⟩ hg hc hl
    change d ≤ 3*min 1 (U*exp (-4*c*t*(1-t)))
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤3),mul_one]
    apply le_min capped
    change d ≤ 3*(g:ℝ)*x*exp (-4*c*t*(1-t)) at dec
    dsimp [U]
    linarith only [dec])
  have ep : 0 ≤ ∫ t in (0:ℝ)..b, E t := intervalIntegral.integral_nonneg b0 (fun t _ => by dsimp [E]; positivity)
  have whole := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ:=MeasureTheory.volume) 0 b) (cont.intervalIntegrable b 1)
  have tail : (∫ t in (0:ℝ)..1, E t) ≤ 6*(g:ℝ)^2*(1+log U)/m := by
    dsimp only [E]
    rw [intervalIntegral.integral_const_mul]
    have e := mul_le_mul_of_nonneg_left (integral_capped_exponential U1 cp) (by norm_num : (0:ℝ)≤3)
    apply e.trans_eq
    dsimp [c]
    field_simp
    ring
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at left
  rw [← integral_deviation, ← intervalIntegral.integral_add_adjacent_intervals (int 0 b) (int b 1)]
  change (∫ t in 0..b, D t)+(∫ t in b..1, D t) ≤ b*(sqrt H/B+3-R)+6*(g:ℝ)^2*(1+log U)/m
  change (∫ t in b..1, D t) ≤ ∫ t in b..1, E t at right
  linarith only [left,right,ep,whole,tail]

/-- For each fixed g every sufficiently large first gap works
simultaneously for all array lengths. The threshold is effective. -/
theorem all_length_logarithmic_sign {n h g : ℕ} (hh : 2≤h) (hg : 2≤g) (hc : h.Coprime g)
    (B : ℝ) (hB : 1≤B) (floor : (g:ℝ)*sqrt h/B≤psi h g)
    (scale : 3*B+12*B^3*(g:ℝ)^2*(1+log ((g:ℝ)*sqrt (sqrt h))) ≤ sqrt h) : meanLast n h g ≤ n*psi h g := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  let H : ℝ := N+1
  let x := sqrt (sqrt H)
  let m : ℝ := (n/(N+1):ℕ)
  let S := (range g).erase 0
  have hN : 0<N := by omega
  have Bp : 0<B := by linarith
  have gp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have g1 : (1:ℝ)≤g := by exact_mod_cast (show 1≤g by omega)
  have x1 : 1≤x := by
    dsimp [x,H]; exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg N (α:=ℝ)]))
  let U := (g:ℝ)*x
  have U1 : 1≤U := one_le_mul_of_one_le_of_one_le g1 x1
  have log0 := Real.log_nonneg U1
  have target : 12*B^2*(g:ℝ)^2*(1+log U) ≤ sqrt H/B-3 := by
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ Bp).mpr
    have e : 3*B+12*B^3*(g:ℝ)^2*(1+log U) ≤ sqrt H := by simpa only [Nat.cast_succ,H,U,x] using scale
    linarith only [e]
  by_cases zero : n/(N+1)=0
  · apply shallow_sign_of_reference hh hg hc B hB floor
    change 3*B^3*(((n/(N+1):ℕ):ℝ)+1) ≤ sqrt (N+1:ℕ)
    rw [zero,Nat.cast_zero,zero_add,mul_one,Nat.cast_add_one]
    have sz := mul_le_mul (one_le_pow₀ g1 (n:=2)) (show 1≤1+log U by linarith) (by norm_num) (sq_nonneg _)
    have hp := mul_le_mul_of_nonneg_left sz (show 0≤12*B^3 by positivity)
    have e : 3*B+12*B^3*(g:ℝ)^2*(1+log U) ≤ sqrt H := by simpa only [Nat.cast_succ,H,U,x] using scale
    change _ ≤ sqrt H
    nlinarith only [hp,e,hB,show 0≤B^3 by positivity]
  have hm : 0<n/(N+1) := Nat.pos_of_ne_zero zero
  have m1 : 1≤m := by dsimp [m]; exact_mod_cast (Nat.succ_le_of_lt hm)
  have mp : 0<m := by linarith
  let b := 1/(B^2*(m+1))
  let T := 6*(g:ℝ)^2*(1+log U)/m
  have bp : 0<b := by dsimp [b]; positivity
  have t0 : 0≤T := by dsimp [T]; positivity
  have payment : T ≤ b*(sqrt H/B-3) := by
    dsimp [T,b]
    rw [one_div_mul_eq_div,div_le_div_iff₀ mp (by positivity)]
    have coarse := mul_le_mul_of_nonneg_left (show m+1≤2*m by linarith)
      (by positivity : 0 ≤ 6*(g:ℝ)^2*(1+log U)*B^2)
    nlinarith only [coarse,mul_le_mul_of_nonneg_right target mp.le]
  have sc : (S.card:ℝ)≤g := by
    exact_mod_cast (show S.card ≤ g from (card_le_card (erase_subset _ _)).trans_eq (card_range _))
  have f : (g:ℝ)*(sqrt H/B)≤psi (N+1) g := by simpa only [H,Nat.cast_succ,mul_div_assoc] using floor
  have each (i : Fin n) : (∑ j ∈ S, (observedArc (N+1) g j i-referenceArc (N+1) g j)) ≤ 0 := by
    have upper := sum_le_sum (s:=S) (fun j hj => integrated_log_sources hN g j i (by omega) hc
      (mem_range.mp (mem_erase.mp hj).2) B hB hm)
    change _ ≤ ∑ j ∈ S, (b*(sqrt H/B+3-referenceArc (N+1) g j)+T) at upper
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at upper
    have iden : (∑ j ∈ S, referenceArc (N+1) g j) = 2*psi (N+1) g := by unfold psi; ring
    rw [iden] at upper
    have cap := mul_le_mul_of_nonneg_right sc (by positivity : 0≤b*(sqrt H/B+3)+T)
    have paid := mul_le_mul_of_nonneg_left payment gp.le
    have ref := mul_le_mul_of_nonneg_left f bp.le
    rw [sum_sub_distrib,iden]
    nlinarith only [upper,cap,paid,ref]
  have total := sum_nonpos (s:=univ) (fun i _ => each i)
  change ∑ i : Fin n, ∑ j ∈ (range g).erase 0, _ ≤ 0 at total
  rw [← two_mul_lastCost_error (by omega : 0<N+1) (by omega : 0<g) hc] at total
  unfold meanLast
  linarith only [total]

theorem all_length_logarithmic_six {n h g : ℕ} (hh : 32≤h) (hg : 6≤g) (hc : h.Coprime g)
    (scale : 48+49152*(g:ℝ)^2*(1+log ((g:ℝ)*sqrt (sqrt h))) ≤ sqrt h) :
    meanLast n h g ≤ n*psi h g := by
  apply all_length_logarithmic_sign (by omega) (by omega) hc 16 (by norm_num) (psi_sixteenth hh hg)
  norm_num
  exact scale

end Shellsort.JK
