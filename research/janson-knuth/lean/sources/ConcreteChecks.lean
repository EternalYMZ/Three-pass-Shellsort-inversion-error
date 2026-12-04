import PhysicalCriterion

/-! Concrete checks of the natural cross multiplication in both gap orders. -/
namespace Shellsort.JK.Certified
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem six_key_numerators :
    (permutationNumerator 6 3 5, referenceNumerator 3 5) = (5328,46) ∧
    (permutationNumerator 6 5 3, referenceNumerator 5 3) = (4464,118) := by decide

theorem seven_key_numerators :
    (permutationNumerator 7 3 4, referenceNumerator 3 4) = (40368,24) ∧
    (permutationNumerator 7 4 3, referenceNumerator 4 3) = (37008,32) := by decide

theorem strict_both_orders_six_seven :
    actualCost 6 3 5 < 6*psi 3 5 ∧ actualCost 6 5 3 < 6*psi 5 3 ∧
    actualCost 7 3 4 < 7*psi 3 4 ∧ actualCost 7 4 3 < 7*psi 4 3 := by
  obtain ⟨a,b⟩ := six_key_numerators
  obtain ⟨c,d⟩ := seven_key_numerators
  simp only [Prod.mk.injEq] at a b c d
  refine ⟨(actual_lt_iff_naturals 6 3 5 (by decide) (by decide) (by decide)).2 ?_,
    (actual_lt_iff_naturals 6 5 3 (by decide) (by decide) (by decide)).2 ?_,
    (actual_lt_iff_naturals 7 3 4 (by decide) (by decide) (by decide)).2 ?_,
    (actual_lt_iff_naturals 7 4 3 (by decide) (by decide) (by decide)).2 ?_⟩
  · rw [a.1,a.2]
    decide
  · rw [b.1,b.2]
    decide
  · rw [c.1,c.2]
    decide
  · rw [d.1,d.2]
    decide

end Shellsort.JK.Certified
