import SharpReward
import Shellsort.FirstPassUpper
/-! Uniform random input with first gap two and variable second gap. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families

theorem arc_two_low (k w : ℕ) (hw : w ≤ k) :
    referenceArc 2 (2*k+1) w = (w:ℝ)/(2*k+1) := by
  have hz : 2*w/(2*k+1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [referenceArc_eq_binomial_sum]
  norm_num [Finset.sum_range_succ, hz]

theorem arc_two_high (k w : ℕ) (hw : k < w) (hW : w < 2*k+1) :
    referenceArc 2 (2*k+1) w = 1 - (w:ℝ)/(2*k+1) := by
  have hz : 2*w/(2*k+1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [referenceArc_eq_binomial_sum]
  norm_num [Finset.sum_range_succ, hz]

theorem psi_first_two (k : ℕ) :
    psi 2 (2*k+1) = (k:ℝ)*(k+1)/(2*(2*k+1)) := by
  let A := fun w => referenceArc 2 (2*k+1) w
  have ha : A 0 = 0 := by simp [A, arc_two_low k 0 (Nat.zero_le _)]
  have low : (∑ w ∈ Finset.range (k+1), A w) = (∑ w ∈ Finset.range (k+1), (w:ℝ))/(2*k+1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i hi => arc_two_low k i (by have := Finset.mem_range.mp hi; omega))
  have high : (∑ j ∈ Finset.range k, A (k+1+j)) = (∑ j ∈ Finset.range k, ((k:ℝ)-j))/(2*k+1) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show A (k+1+j) = _ from arc_two_high k (k+1+j) (by omega) (by have := Finset.mem_range.mp hj; omega)]
    push_cast
    field_simp
    ring
  have un : (∑ w ∈ (Finset.range (2*k+1)).erase 0, A w) = ∑ w ∈ Finset.range (2*k+1), A w := by
    simpa only [ha, add_zero] using Finset.sum_erase_add _ A (Finset.mem_range.mpr (by omega : 0 < 2*k+1))
  change (∑ w ∈ (Finset.range (2*k+1)).erase 0, A w)/2 = _
  rw [un, show 2*k+1=k+1+k by omega, Finset.sum_range_add, low, high,
    Finset.sum_range_succ (f := fun w => (w:ℝ)), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hv : 0 < (2*(k:ℝ)+1) := by positivity
  field_simp
  ring

/-- Actual ordinary last-pass cost after both physical sorts; the bound is
uniform in the second gap, including when it exceeds the array length. -/
theorem actual_two_first_upper (n g : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) g) 1 (by decide) : ℝ)) ≤
      n * (1+Real.sqrt (2*n)/2) := by
  have e := uniformAverage_mono _ _ (fun p : RankPlacement n =>
    (ordinaryInsertionCost_le_footrule (gapSort (gapSort p 2) g)).trans
      (gapSort_footrule_le (gapSort p 2) g))
  have f := uniform_onePass_footrule_bound n 2 (by decide)
  norm_num at f
  exact e.trans (by simpa only [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), mul_comm (Real.sqrt (n:ℝ)) (Real.sqrt 2)] using f)

/-- A quadratic-in-gap range of genuine signed JK inequalities for two sources. -/
theorem sign_two_first_window (n k : ℕ)
    (hn : 1 + Real.sqrt (2*n) / 2 ≤ (k:ℝ)*(k+1)/(2*(2*k+1))) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) (2*k+1)) 1 (by decide) : ℝ)) ≤ n * psi 2 (2*k+1) := by
  rw [psi_first_two]
  exact (actual_two_first_upper n (2*k+1)).trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem sign_two_first_quadratic {n k : ℕ} (hk : 8 ≤ k) (hn : 32*n ≤ k*k) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) (2*k+1)) 1 (by decide) : ℝ)) ≤ n * psi 2 (2*k+1) := by
  apply sign_two_first_window
  have hs : Real.sqrt (2*(n:ℝ)) ≤ k/4 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have e : 32*(n:ℝ) ≤ (k:ℝ)*k := by exact_mod_cast hn
    nlinarith
  have hk' : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  apply le_trans (by linarith : 1+Real.sqrt (2*(n:ℝ))/2 ≤ (k:ℝ)/4)
  apply (le_div_iff₀ (by positivity : 0 < 2*(2*(k:ℝ)+1))).mpr
  nlinarith

end Shellsort.JK.Families

