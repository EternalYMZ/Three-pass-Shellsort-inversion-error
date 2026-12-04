import SignedFourierTail
import ShallowSign
import BlockPhysical
import TruncatedExponential

noncomputable section
namespace Shellsort.JK
open Finset Real FirstError
open scoped BigOperators

private theorem integrated_descending_sources {N n : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n)
    (hg : 0<g) (desc : g≤N+1) (hc : (N+1).Coprime g) (hl : ell<g) (B : ℝ) (hB : 1≤B) (hm : 0<n/(N+1)) :
    let H : ℝ := N+1
    let m : ℝ := (n/(N+1):ℕ)
    let b := min 1 ((g:ℝ)^2/(32*B^4*(m+1)))
    observedArc (N+1) g ell i - referenceArc (N+1) g ell ≤
      b*(sqrt H/B+3-referenceArc (N+1) g ell) +
        (if 32*B^4*(m+1)≤(g:ℝ)^2 then 0 else 6*(g:ℝ)^2*(1+log ((g:ℝ)*sqrt (sqrt H)))/m) := by
  let H : ℝ := N+1
  let m : ℝ := (n/(N+1):ℕ)
  let x := sqrt (sqrt H)
  let b := min 1 ((g:ℝ)^2/(32*B^4*(m+1)))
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
  have b1 : b≤1 := min_le_left _ _
  have lo (t : ℝ) (ht : t∈Set.Icc 0 b) : D t ≤ sqrt H/B+3-R := by
    have d := (block_deviation_bounds hN g ell i t ⟨ht.1,ht.2.trans b1⟩ hg desc hc hl).2
    have limit := (le_div_iff₀ (by positivity : 0<32*B^4*(m+1))).mp
      (ht.2.trans (min_le_right 1 ((g:ℝ)^2/(32*B^4*(m+1)))))
    have inner : sqrt (2*(m+1)*t) ≤ (g:ℝ)/(4*B^2) := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (mul_nonneg (by positivity) ht.1),div_pow]
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [limit]
    have rad : sqrt (4*H/(g:ℝ)*sqrt (2*(m+1)*t)) ≤ sqrt H/B := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by dsimp [H]; positivity)).mp
      rw [Real.sq_sqrt (by dsimp [H]; positivity),div_pow,Real.sq_sqrt (by dsimp [H]; positivity)]
      calc
        _ ≤ 4*H/g*((g:ℝ)/(4*B^2)) := mul_le_mul_of_nonneg_left inner (by dsimp [H]; positivity)
        _ = _ := by field_simp
    change D t ≤ sqrt (4*((N+1:ℕ):ℝ)/g*sqrt (2*(m+1)*t))+3-R at d
    simp only [Nat.cast_succ] at d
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
  change (observedArc (N+1) g ell i-referenceArc (N+1) g ell) ≤
    b*(sqrt H/B+3-R)+(if 32*B^4*(m+1)≤(g:ℝ)^2 then 0 else 6*(g:ℝ)^2*(1+log U)/m)
  by_cases covers : 32*B^4*(m+1)≤(g:ℝ)^2
  · have eq : b=1 := min_eq_left ((le_div_iff₀ (by positivity : 0<32*B^4*(m+1))).mpr (by simpa using covers))
    change (observedArc (N+1) g ell i-referenceArc (N+1) g ell) ≤
      b*(sqrt H/B+3-R)+(if 32*B^4*(m+1)≤(g:ℝ)^2 then 0 else _)
    simp only [covers,ite_true,add_zero,← integral_deviation]
    simpa only [eq] using left
  simp only [covers,ite_false]
  rw [← integral_deviation, ← intervalIntegral.integral_add_adjacent_intervals (int 0 b) (int b 1)]
  change (∫ t in 0..b, D t)+(∫ t in b..1, D t) ≤ b*(sqrt H/B+3-R)+6*(g:ℝ)^2*(1+log U)/m
  change (∫ t in b..1, D t) ≤ ∫ t in b..1, E t at right
  linarith only [left,right,ep,whole,tail]

/-- For each fixed g every sufficiently large first gap works
simultaneously for all array lengths. The threshold is effective. -/
theorem descending_logarithmic_sign {n h g : ℕ} (hh : 2≤h) (hg : 2≤g) (desc : g≤h) (hc : h.Coprime g)
    (B : ℝ) (hB : 1≤B) (floor : (g:ℝ)*sqrt h/B≤psi h g)
    (scale : 3*B+384*B^5*(1+log ((g:ℝ)*sqrt (sqrt h))) ≤ sqrt h) : meanLast n h g ≤ n*psi h g := by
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
  have target : 384*B^4*(1+log U) ≤ sqrt H/B-3 := by
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ Bp).mpr
    have e : 3*B+384*B^5*(1+log U) ≤ sqrt H := by simpa only [Nat.cast_succ,H,U,x] using scale
    linarith only [e]
  by_cases zero : n/(N+1)=0
  · apply shallow_sign_of_reference hh hg hc B hB floor
    change 3*B^3*(((n/(N+1):ℕ):ℝ)+1) ≤ sqrt (N+1:ℕ)
    rw [zero,Nat.cast_zero,zero_add,mul_one,Nat.cast_add_one]
    have e : 3*B+384*B^5*(1+log U) ≤ sqrt H := by simpa only [Nat.cast_succ,H,U,x] using scale
    have xcap : B^3≤B^5 := by
      have p := mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n:=2)) (by positivity : 0≤B^3)
      nlinarith only [p]
    change _ ≤ sqrt H
    nlinarith only [e,hB,xcap,mul_nonneg (by positivity : 0≤B^5) log0,show 0≤B^5 by positivity]
  have hm : 0<n/(N+1) := Nat.pos_of_ne_zero zero
  have m1 : 1≤m := by dsimp [m]; exact_mod_cast (Nat.succ_le_of_lt hm)
  have mp : 0<m := by linarith
  let b := min 1 ((g:ℝ)^2/(32*B^4*(m+1)))
  let T := if 32*B^4*(m+1)≤(g:ℝ)^2 then 0 else 6*(g:ℝ)^2*(1+log U)/m
  have bp : 0<b := by dsimp [b]; positivity
  have t0 : 0≤T := by dsimp [T]; split <;> positivity
  have payment : T ≤ b*(sqrt H/B-3) := by
    by_cases c : 32*B^4*(m+1)≤(g:ℝ)^2
    · simp only [T,c,ite_true]
      apply mul_nonneg bp.le
      exact (show 0≤384*B^4*(1+log U) by positivity).trans target
    · have small : (g:ℝ)^2/(32*B^4*(m+1))≤1 := (div_le_one (by positivity)).mpr (by linarith only [lt_of_not_ge c])
      simp only [T,c,ite_false,b,min_eq_right small]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ mp (by positivity)]
      have factor := mul_le_mul_of_nonneg_left (show m+1≤2*m by linarith)
        (by positivity : 0≤192*(g:ℝ)^2*(1+log U)*B^4)
      have cost := mul_le_mul_of_nonneg_right target (by positivity : 0≤(g:ℝ)^2*m)
      nlinarith only [factor,cost]
  have sc : (S.card:ℝ)≤g := by
    exact_mod_cast (show S.card ≤ g from (card_le_card (erase_subset _ _)).trans_eq (card_range _))
  have f : (g:ℝ)*(sqrt H/B)≤psi (N+1) g := by simpa only [H,Nat.cast_succ,mul_div_assoc] using floor
  have each (i : Fin n) : (∑ j ∈ S, (observedArc (N+1) g j i-referenceArc (N+1) g j)) ≤ 0 := by
    have upper := sum_le_sum (s:=S) (fun j hj => integrated_descending_sources hN g j i (by omega) desc hc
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

end Shellsort.JK
