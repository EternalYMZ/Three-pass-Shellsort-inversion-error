import ParityTerminal

/-! Uniform permutation sign at the actual executed cost for every first gap coprime to two. -/
namespace Shellsort.JK.Certified.Parity

theorem odd_first_second_two (n r : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) ≤ n * psi (2*r+1) 2 :=
  Families.Parity.sign_odd_two n r

/-- No restrictions on the array length, first-gap magnitude, or quotient/remainder. -/
theorem lastCost_second_gap_two (n h : ℕ) (hc : Nat.Coprime h 2) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) 2) 1 (by decide) : ℝ)) ≤ n * psi h 2 := by
  obtain ⟨r,hr⟩ := Nat.coprime_two_right.mp hc
  rw [hr]
  exact odd_first_second_two n r

end Shellsort.JK.Certified.Parity
