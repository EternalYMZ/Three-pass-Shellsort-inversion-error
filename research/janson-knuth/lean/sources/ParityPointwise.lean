import RawBridge
import OddPhysical

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families.Parity
open Shellsort.JK.Certified.Parity

/-- Before threshold integration, the sum of the genuine arc charges for an
odd first gap is bounded by the flat independent-reference charge. -/
theorem odd_two_arc_bound (n r : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)) ≤
      (n:ℝ) * referenceArc (2*r+1) 2 1 := by
  let h := 2*r+1
  let p (s : ℕ) := black n h s t
  have adj (s : ℕ) (_hs : s+1<h)
      (he : sourceTrialLength (n/h) (n%h) s = sourceTrialLength (n/h) (n%h) (s+1)) :
      p (s+1) = 1-p s := by
    change lengthAt n h s = lengthAt n h (s+1) at he
    simp only [p,black,←he,pow_succ]
    ring
  have bd := raw_length_bound n r p (fun s _ => black_mem n h s t ht) adj
  rw [gather_ofFn] at bd
  simp only [zero_add] at bd
  rw [all_deleted_means, fair_as_reference] at bd
  have re : ((2*r:ℕ):ℝ)/2 = r := by push_cast; ring
  rw [re] at bd
  let score (o : Fin h) :=
    mean (productWeight (fun j : Fin (2*r) => bernoulliWeight (p (o.succAbove j).val)))
      (fun z => |(bitCount z:ℝ)-r|)
  change (∑ o : Fin h, (lengthAt n h o.val:ℝ) * (2*score o)) ≤
    (n:ℝ) * (2*referenceArc h 2 1) at bd
  rw [physical_arc_sum]
  change (∑ o : Fin h, (lengthAt n h o.val:ℝ)*score o) ≤ (n:ℝ)*referenceArc h 2 1
  have e : (∑ o : Fin h, (lengthAt n h o.val:ℝ)*(2*score o)) =
      2* ∑ o : Fin h, (lengthAt n h o.val:ℝ)*score o := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [e] at bd
  linarith

end Shellsort.JK.Families.Parity
end
