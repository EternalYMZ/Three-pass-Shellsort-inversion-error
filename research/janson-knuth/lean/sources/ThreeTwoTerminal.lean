import ThreeTwoOwners
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Shellsort.JK.Families.ThreeTwo

theorem even_integral (q : ℕ) :
    (∫ t : ℝ in 0..1, (1-2*t)^(2*q)) = 1/(2*(q:ℝ)+1) := by
  have e := intervalIntegral.integral_comp_sub_mul (a:=(0:ℝ)) (b:=1)
    (fun x : ℝ => x^(2*q)) (by norm_num : (2:ℝ) ≠ 0) 1
  rw [e, integral_pow]
  norm_num [pow_succ, pow_mul]
  ring

theorem signed_observed {n : ℕ} (i : Fin n) :
    2*(observedArc 3 2 1 i-1/2) =
      ∫ t : ℝ in 0..1, sign (i.val%3) * (1-2*t)^(otherSlots n (i.val%3)).card := by
  let F := fun p : RankPlacement n => |(taggedSubsetArcCount 3 2 1 i (tagLowerState p i).val : ℝ)-1|
  have obs : observedArc 3 2 1 i = uniformAverage F := rfl
  rw [obs, ← signed_pivot]
  change 2*(uniformAverage F-1/2) = uniformAverage (fun p => 2*F p + (-1))
  rw [uniformAverage_add, uniformAverage_const_mul, uniformAverage_const]
  ring

theorem reference_half : referenceArc 3 2 1 = 1/2 := by
  rw [referenceArc_eq_binomial_sum]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem deficit_exact (n : ℕ) :
    (n : ℝ) * psi 3 2 - uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 3) 2) 1 (by decide) : ℝ)) =
      (outstanding n : ℝ) / (4 * (2*(pairs n : ℝ)+1)) := by
  have W : (Finset.range 2).erase 0 = {1} := by decide
  have e := two_mul_lastCost_error (n:=n) (h:=3) (g:=2) (by decide) (by decide) (by decide)
  simp only [W, Finset.sum_singleton, reference_half] at e
  have E : 2 * (∑ i : Fin n, (observedArc 3 2 1 i - 1/2)) =
    -(outstanding n : ℝ) / (2*(pairs n : ℝ)+1) := by
    rw [Finset.mul_sum]
    simp_rw [signed_observed]
    rw [← intervalIntegral.integral_finsetSum (fun (i : Fin n) _ => by
      apply Continuous.intervalIntegrable
      fun_prop)]
    simp_rw [aggregate]
    rw [intervalIntegral.integral_const_mul, even_integral]
    ring
  rw [neg_div] at E
  rw [mul_comm (4:ℝ), ←div_div]
  linarith only [e,E]

theorem sign_all_lengths (n : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 3) 2) 1 (by decide) : ℝ)) ≤ n * psi 3 2 := by
  apply sub_nonneg.mp
  rw [deficit_exact]
  positivity

theorem equality_lengths {n : ℕ} (hn : 0 < n) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 3) 2) 1 (by decide) : ℝ)) = n * psi 3 2 ↔ n=2 := by
  rw [eq_comm (a := uniformAverage _), ← sub_eq_zero, deficit_exact, div_eq_zero_iff]
  have pos : 0 < (4:ℝ)*(2*(pairs n:ℝ)+1) := by positivity
  have ho : outstanding n=0 ↔ n=2 := by
    dsimp [outstanding]
    split <;> omega
  simp [pos.ne', ho]

end Shellsort.JK.Families.ThreeTwo

