import GroupedBounds
import TernaryTerminal

noncomputable section
namespace Shellsort.JK.ThreePhase
open Set MeasureTheory

/-- The complete three-colour comparison for every actual threshold and length. -/
theorem all_three_thresholds (n m : ℕ) (hc : Nat.Coprime (m+1) 3)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    conditionalScore n m t ≤ (n:ℝ)*referenceArc (m+1) 3 1 :=
  (Grouping.physical_bounds n m hc ht).1

/-- Uniform permutations, actual gap-sorts h then 3, and the true unit-gap insertion count. -/
theorem true_cost_second_three (n h : ℕ) (hc : Nat.Coprime h 3) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) 3) 1 (by decide) : ℝ)) ≤ (n:ℝ)*psi h 3 := by
  cases h with
  | zero => simp at hc
  | succ m =>
    rw [executed_mean_eq_integral hc,ternary_psi hc]
    have e := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      (conditional_continuous (n:=n) hc |>.intervalIntegrable 0 1)
      (intervalIntegrable_const (b:=1) (c:=(n:ℝ)*referenceArc (m+1) 3 1))
      (fun t ht => all_three_thresholds n m hc ht)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using e

end Shellsort.JK.ThreePhase
end
