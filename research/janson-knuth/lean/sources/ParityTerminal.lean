import ParityPointwise

noncomputable section

namespace Shellsort.JK.Families.Parity

/-- True last-pass cost for every input length and every odd first gap when the
second gap is two. The uniform-input mean is taken over all rank placements. -/
theorem sign_odd_two (n r : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) ≤
      n*psi (2*r+1) 2 :=
  Certified.Parity.actual_last_le_of_physical_arc_sum n r (odd_two_arc_bound n r)

end Shellsort.JK.Families.Parity
end
