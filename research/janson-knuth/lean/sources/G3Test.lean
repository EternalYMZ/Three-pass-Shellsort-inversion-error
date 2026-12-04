import G3Median

noncomputable section
namespace Shellsort.JK.G3
open scoped BigOperators

def absoluteCost (n k z : ℕ) :=
  ∑ i ∈ Finset.range (n+1), mass n i * |(i:ℝ)+z-k|

theorem mass_sum_one (n : ℕ) : (∑ i ∈ Finset.range (n+1), mass n i) = 1 := by
  unfold mass
  rw [←Finset.sum_div,total_weight,div_self (by positivity)]

private theorem prefix_sum {K M : ℕ} (hk : K≤M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, if j<K then f j else 0) = ∑ j ∈ Finset.range K, f j := by
  conv_lhs => rw [show M=K+(M-K) by omega,Finset.sum_range_add]
  have left :
      (∑ j ∈ Finset.range K, if j<K then f j else 0) = ∑ j ∈ Finset.range K, f j :=
    Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))
  simp [left]

private theorem abs_step (i z k : ℕ) :
    |(i:ℝ)+(z+1)-k|-|(i:ℝ)+z-k| = 1-2*(if i<k-z then (1:ℝ) else 0) := by
  by_cases h : i<k-z
  · have hz : i+z+1 ≤ k := by omega
    have rr : (i:ℝ)+z+1 ≤ k := by exact_mod_cast hz
    rw [ite_eq_left h,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  · have hz : k ≤ i+z := by omega
    have rr : (k:ℝ) ≤ i+z := by exact_mod_cast hz
    rw [ite_eq_right h,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring

theorem cost_slope (n k z : ℕ) (hk : k-z≤n+1) :
    absoluteCost n k (z+1)-absoluteCost n k z = 1-2*lowerTail n (k-z) := by
  unfold absoluteCost lowerTail
  rw [←Finset.sum_sub_distrib]
  push_cast
  have term (i : ℕ) :
      mass n i * |(i:ℝ)+(z+1)-k| - mass n i * |(i:ℝ)+z-k| =
        mass n i - 2*(if i<k-z then mass n i else 0) := by
    rw [←mul_sub, abs_step]
    split <;> ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,prefix_sum hk,mass_sum_one]

theorem cost_curvature (n k : ℕ) (lo : 1≤k) (hi : k≤n+1) :
    absoluteCost n k 2-2*absoluteCost n k 1+absoluteCost n k 0 = 2*mass n (k-1) := by
  have a := cost_slope n k 0 (by omega)
  have b := cost_slope n k 1 (by omega)
  have last : lowerTail n k = lowerTail n (k-1)+mass n (k-1) := by
    conv_lhs => rw [show k=(k-1)+1 by omega]
    simp [lowerTail,Finset.sum_range_succ]
  simp only [Nat.zero_add,Nat.sub_zero] at a
  linarith

theorem cost_third {k : ℕ} (hk : 1≤k) :
    let n := 3*k-3
    absoluteCost n k 3-3*absoluteCost n k 2+3*absoluteCost n k 1-absoluteCost n k 0 =
      -(2*mass n (k-1))/(2*k-1) := by
  intro n
  by_cases one : k=1
  · subst k
    norm_num [n,absoluteCost,mass,binWeight,Finset.sum_range_succ]
  have two : 2≤k := by omega
  have a := cost_slope n k 0 (by dsimp [n]; omega)
  have b := cost_slope n k 1 (by dsimp [n]; omega)
  have c := cost_slope n k 2 (by dsimp [n]; omega)
  have h₁ : lowerTail n k=lowerTail n (k-1)+mass n (k-1) := by
    conv_lhs => rw [show k=k-1+1 by omega]
    simp [lowerTail,Finset.sum_range_succ]
  have h₂ : lowerTail n (k-1)=lowerTail n (k-2)+mass n (k-2) := by
    conv_lhs => rw [show k-1=k-2+1 by omega]
    simp [lowerTail,Finset.sum_range_succ]
  have step := weight_step (n:=n) (j:=k-2) (by dsimp [n]; omega)
  rw [show k-2+1=k-1 by omega,Nat.cast_sub (by omega : 2≤k)] at step
  have nr : (n:ℝ)=3*k-3 := by dsimp [n]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [nr] at step
  have scaled : (2*(k:ℝ)-1)*mass n (k-2) = (2*k-2)*mass n (k-1) := by
    unfold mass
    rw [mul_div_assoc',mul_div_assoc']
    congr 1
    push_cast at step
    linarith
  have kr : (1:ℝ)≤k := by exact_mod_cast hk
  have den : 0<(2:ℝ)*k-1 := by linarith
  have third : absoluteCost n k 3-3*absoluteCost n k 2+3*absoluteCost n k 1-absoluteCost n k 0 =
      2*(mass n (k-2)-mass n (k-1)) := by
    simp only [Nat.zero_add,Nat.sub_zero] at a
    linarith
  rw [third]
  apply (eq_div_iff den.ne').mpr
  nlinarith

end Shellsort.JK.G3
end

#print axioms Shellsort.JK.G3.cost_slope
#print axioms Shellsort.JK.G3.cost_third
