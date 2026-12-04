import TwoFirstCounts
import TwoSources

/-! Actual permutation cost and the one-dimensional paired source comparison. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Certified.TwoFirst
open Finset MeasureTheory

theorem half_indicator_sum (k : ℕ) :
    (∑ x : Cycle k, if x.val<k then (1:ℝ) else 0) = k := by
  have eq := (overlap_indicator k 0).symm
  rw [show overlap k 0 = k by simpa using overlap_small k 0 (Nat.zero_le k)] at eq
  calc
    _ = ∑ x : Cycle k, (if x.val<k then (1:ℝ) else 0) * (if (x+0).val<k then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro x _
      rw [add_zero]
      split <;> norm_num
    _ = _ := eq

theorem circle_sum (k : ℕ) : (∑ z : Cycle k, (circle k z : ℝ)) = k*(k+1) := by
  let I (x : Cycle k) : ℝ := if x.val<k then 1 else 0
  have mass : ∑ x, I x = (k:ℝ) := half_indicator_sum k
  have shift (x : Cycle k) : (∑ z, I (x+z)) = k := (Equiv.sum_comp (Equiv.addLeft x) I).trans mass
  have ov : (∑ z : Cycle k, ∑ x : Cycle k, I x * I (x+z)) = k*k := by
    rw [sum_comm]
    simp_rw [← mul_sum, shift]
    rw [← sum_mul, mass]
  simp_rw [circle_indicator]
  rw [sum_sub_distrib]
  change (∑ _z : Cycle k, (k:ℝ)) - (∑ z : Cycle k, ∑ x : Cycle k, I x * I (x+z)) = _
  rw [ov, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem actual_pair_integral (n k : ℕ) :
    2*actualCost n 2 (2*k+1) = ∫ t : ℝ in 0..1,
      (sourceSize n 0 : ℝ)*pairMean k 0 (sourceSize n 0-1) (sourceSize n 1) t +
        (sourceSize n 1 : ℝ)*pairMean k 1 (sourceSize n 0) (sourceSize n 1-1) t := by
  have hg : 0<2*k+1 := by omega
  have hc : Nat.Coprime 2 (2*k+1) := (Nat.coprime_two_right.mpr ⟨k,rfl⟩).symm
  rw [actualCost_pivot_sum n 2 (2*k+1) (by decide) hg hc]
  simp_rw [uniform_slot_integral]
  have cont (i : Fin n) : Continuous (fun t : ℝ => slotThreshold 2 (2*k+1) i t) := by
    simp_rw [slotThreshold_powerset]
    fun_prop
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro t _
  simpa [byOwner] using slot_sum_by_owner n k t

/-- The single pointwise comparison involves only the two explicitly deleted independent
binomial pairs. Every other premise has been discharged for the genuine last pass. -/
theorem lastCost_le_of_pair_comparison (n k : ℕ)
    (compare : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (sourceSize n 0 : ℝ)*pairMean k 0 (sourceSize n 0-1) (sourceSize n 1) t +
        (sourceSize n 1 : ℝ)*pairMean k 1 (sourceSize n 0) (sourceSize n 1-1) t ≤
      n*(k:ℝ)*(k+1)/(2*k+1)) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) (2*k+1)) 1 (by decide) : ℝ)) ≤ n*psi 2 (2*k+1) := by
  let F (t : ℝ) := (sourceSize n 0 : ℝ)*pairMean k 0 (sourceSize n 0-1) (sourceSize n 1) t +
    (sourceSize n 1 : ℝ)*pairMean k 1 (sourceSize n 0) (sourceSize n 1-1) t
  let target := n*(k:ℝ)*(k+1)/(2*k+1)
  have hf : F = fun t => ∑ i : Fin n, slotThreshold 2 (2*k+1) i t := by
    funext t
    simpa [F,byOwner] using (slot_sum_by_owner n k t).symm
  have ct : Continuous F := by
    rw [hf]
    simp_rw [slotThreshold_powerset]
    fun_prop
  have up := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    zero_le_one (ct.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1 : IntervalIntegrable (fun _ : ℝ => target) volume 0 1) compare
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at up
  have cost : 2*actualCost n 2 (2*k+1) = ∫ t : ℝ in 0..1, F t := actual_pair_integral n k
  rw [← cost] at up
  have ref : target = 2*(n*psi 2 (2*k+1)) := by
    rw [Families.psi_first_two]
    dsimp [target]
    have h : (2*(k:ℝ)+1) ≠ 0 := by positivity
    field_simp
  rw [ref] at up
  change actualCost n 2 (2*k+1) ≤ _
  linarith

end Shellsort.JK.Certified.TwoFirst
end
