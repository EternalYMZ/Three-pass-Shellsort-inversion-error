import ThreeFinal
import AssemblyWeight
import PhysicalOne

noncomputable section
namespace Shellsort.JK.ThreePhase
open Set Grouping

private theorem remaining_count (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3) :
    (residual n h).length=1 ∨ (residual n h).length=2 ∨ (residual n h).length=4 := by
  rw [residual_length]
  rcases residual_cases n h hh hc with ⟨_,A⟩ | ⟨_,A⟩
  all_goals rcases A with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> omega

theorem strict_threshold_of_two_keys {n m : ℕ} (hn : 2 ≤ n) (hh : 2 ≤ m+1)
    (hc : Nat.Coprime (m+1) 3) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    conditionalScore n m t < (n:ℝ)*referenceArc (m+1) 3 1 := by
  apply (physical_bounds n m hc ht).2
  rcases remaining_count n (m+1) (Nat.succ_pos m) hc with single | multiple
  · apply Or.inl
    rcases positive_triple_or_one (by omega : 0<n) hh single with long | short | impossible
    · exact positive_length_of_slots (Or.inl long)
    · exact positive_length_of_slots (Or.inr short)
    · omega
  · rcases positive_residual_or_block n (m+1) (by omega) (Nat.succ_pos m) hc with mass | block
    · exact Or.inr (real_residual_marked_strict n (m+1) (Nat.succ_pos m) hc ht multiple mass)
    · exact Or.inl block

/-- Strict signed Janson–Knuth for every positive length and every coprime first gap >=2
when the second gap is three. Only the physical sort, a uniform input and psi occur. -/
theorem true_cost_second_three_strict (n h : ℕ) (hn : 0<n) (hh : 2≤h) (hc : Nat.Coprime h 3) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) 3) 1 (by decide) : ℝ)) < (n:ℝ)*psi h 3 := by
  by_cases one : n=1
  · subst n
    exact one_key_strict hh (by decide)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  apply executed_mean_lt hc (fun _ ht => all_three_thresholds n m hc ht)
  exact ⟨0,⟨le_rfl,zero_le_one⟩,strict_threshold_of_two_keys (by omega) hh hc ⟨le_rfl,zero_le_one⟩⟩

end Shellsort.JK.ThreePhase
end
