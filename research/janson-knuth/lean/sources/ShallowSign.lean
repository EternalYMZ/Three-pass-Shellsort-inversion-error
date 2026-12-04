import ShallowPhysical
import IdleFirstRms

noncomputable section
namespace Shellsort.JK
open Finset Real FirstError
open scoped BigOperators

private theorem integrated_shallow {N n : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n)
    (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) (B : ℝ) (hB : 1≤B) :
    let H : ℝ := N+1
    let L : ℝ := ((n/(N+1):ℕ):ℝ)+1
    let b := 1/(B^2*L)
    observedArc (N+1) g ell i - referenceArc (N+1) g ell ≤
      3 + b*(sqrt H/B - referenceArc (N+1) g ell) := by
  let H : ℝ := N+1
  let L : ℝ := ((n/(N+1):ℕ):ℝ)+1
  let b := 1/(B^2*L)
  let D := deviation N g ell i
  let R := referenceArc (N+1) g ell
  have Bp : 0<B := by linarith
  have L1 : 1≤L := by dsimp [L]; linarith only [Nat.cast_nonneg (n/(N+1)) (α:=ℝ)]
  have Lp : 0<L := by linarith
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤1 := (div_le_one (mul_pos (sq_pos_of_pos Bp) Lp)).mpr
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) L1)
  have hp : 0≤H := by dsimp [H]; positivity
  have lo (t : ℝ) (ht : t∈Set.Icc 0 b) : D t ≤ sqrt H/B+3-R := by
    have t1 := ht.2.trans b1
    have bound := (shallow_deviation_bounds hN g ell i t ⟨ht.1,t1⟩ hg hc hl).2
    have rad : sqrt ((N:ℝ)*L*t) ≤ sqrt H/B := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) Lp.le) ht.1),div_pow,Real.sq_sqrt hp]
      apply (le_div_iff₀ (sq_pos_of_pos Bp)).mpr
      have cap := (le_div_iff₀ (mul_pos (sq_pos_of_pos Bp) Lp)).mp ht.2
      have lift := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N (α:=ℝ))
      dsimp [H]; nlinarith only [lift]
    linarith only [bound,rad]
  have hi (t : ℝ) (ht : t∈Set.Icc b 1) : D t ≤ 3 :=
    (shallow_deviation_bounds hN g ell i t ⟨b0.trans ht.1,ht.2⟩ hg hc hl).1
  have int (a c : ℝ) := (continuous_deviation N g ell i).intervalIntegrable a c (μ:=MeasureTheory.volume)
  have left := intervalIntegral.integral_mono_on b0 (int 0 b) intervalIntegrable_const lo
  have right := intervalIntegral.integral_mono_on b1 (int b 1) intervalIntegrable_const hi
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at left right
  rw [← integral_deviation, ← intervalIntegral.integral_add_adjacent_intervals (int 0 b) (int b 1)]
  change (∫ t in 0..b, D t)+(∫ t in b..1, D t) ≤ 3+b*(sqrt H/B-R)
  linarith only [left,right]

/-- A uniform signed region for all source chains, attained by the true
pivot at every slot, with no condition on the residue of the array length. -/
theorem shallow_sign_of_reference {n h g : ℕ} (hh : 2≤h) (hg : 2≤g) (hc : h.Coprime g)
    (B : ℝ) (hB : 1≤B) (floor : (g:ℝ)*sqrt h/B ≤ psi h g)
    (scale : 3*B^3*(((n/h:ℕ):ℝ)+1) ≤ sqrt h) : meanLast n h g ≤ n*psi h g := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  have hN : 0<N := by omega
  let H : ℝ := (N:ℝ)+1
  let L : ℝ := ((n/(N+1):ℕ):ℝ)+1
  let b := 1/(B^2*L)
  let S := (range g).erase 0
  have gp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have Bp : 0<B := by linarith
  have Lp : 0<L := by dsimp [L]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have gain : 3≤b*(sqrt H/B) := by
    dsimp [b]
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos Bp) Lp)).mpr
    apply (le_div_iff₀ Bp).mpr
    simpa only [Nat.cast_succ] using (show 3*(B^2*L)*B≤sqrt H by
      change 3*B^3*L≤sqrt (N+1:ℕ) at scale
      simpa only [Nat.cast_succ,H,show 3*(B^2*L)*B=3*B^3*L by ring] using scale)
  have sc : (S.card:ℝ)≤g := by
    exact_mod_cast (show S.card ≤ g from (card_le_card (erase_subset _ _)).trans_eq (card_range _))
  have f : (g:ℝ)*(sqrt H/B) ≤ psi (N+1) g := by
    simpa only [H,Nat.cast_succ,mul_div_assoc] using floor
  have each (i : Fin n) : (∑ j ∈ S, (observedArc (N+1) g j i-referenceArc (N+1) g j)) ≤ 0 := by
    have upper := sum_le_sum (s:=S) (fun j hj => integrated_shallow hN g j i (by omega) hc
      (mem_range.mp (mem_erase.mp hj).2) B hB)
    change _ ≤ ∑ j ∈ S, (3+b*(sqrt H/B-referenceArc (N+1) g j)) at upper
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at upper
    have identity : (∑ j ∈ S, referenceArc (N+1) g j) = 2*psi (N+1) g := by unfold psi; ring
    rw [identity] at upper
    have cap := mul_le_mul_of_nonneg_right sc (by positivity : 0≤3+b*(sqrt H/B))
    have paid := mul_le_mul_of_nonneg_left gain gp.le
    have ref := mul_le_mul_of_nonneg_left f bp.le
    rw [sum_sub_distrib,identity]
    nlinarith only [upper,cap,paid,ref]
  have total := sum_nonpos (s:=univ) (fun i _ => each i)
  change ∑ i : Fin n, ∑ j ∈ (range g).erase 0, _ ≤ 0 at total
  rw [← two_mul_lastCost_error (by omega : 0<N+1) (by omega : 0<g) hc] at total
  unfold meanLast
  linarith only [total]

theorem all_gaps_shallow_sign {n h g : ℕ} (hh : 2≤h) (hg : 2≤g) (hc : h.Coprime g)
    (scale : (192000*(n/h+1))^2 ≤ h) : meanLast n h g ≤ n*psi h g := by
  apply shallow_sign_of_reference hh hg hc 40 (by norm_num) (psi_sqrt_lower hh hg)
  apply (le_sqrt (by positivity) (by positivity)).mpr
  norm_num
  exact_mod_cast scale

theorem six_and_above_shallow_sign {n h g : ℕ} (hh : 32≤h) (hg : 6≤g) (hc : h.Coprime g)
    (scale : (12288*(n/h+1))^2 ≤ h) : meanLast n h g ≤ n*psi h g := by
  apply shallow_sign_of_reference (by omega) (by omega) hc 16 (by norm_num) (psi_sixteenth hh hg)
  apply (le_sqrt (by positivity) (by positivity)).mpr
  norm_num
  exact_mod_cast scale

end Shellsort.JK
