import TwoFirstTerminal
import CircleLaw

/-! Every array length and every coprime second gap when the first gap is two. -/
noncomputable section
namespace Shellsort.JK.Certified.TwoFirst

theorem all_pair_comparison (n k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (sourceSize n 0 : ℝ)*pairMean k 0 (sourceSize n 0-1) (sourceSize n 1) t +
      (sourceSize n 1 : ℝ)*pairMean k 1 (sourceSize n 0) (sourceSize n 1-1) t ≤
    n*(k:ℝ)*(k+1)/(2*k+1) := by
  rw [show n*(k:ℝ)*(k+1)/(2*k+1) = n*fairCost k by unfold fairCost; ring]
  by_cases h0 : n=0
  · subst n
    norm_num [sourceSize,sourceTrialLength]
  by_cases h1 : n=1
  · subst n
    have e : pairMean k 0 0 0 t=0 := by
      simp [pairMean,F09Second.countAverage,mean,pairReward,bitCount,circle]
    have pos : 0 ≤ fairCost k := by unfold fairCost; positivity
    simpa [sourceSize,sourceTrialLength,e] using pos
  let m := n/2-1
  have q : n/2=m+1 := by dsimp [m]; omega
  by_cases mod0 : n%2=0
  · have len (s : ℕ) : sourceSize n s=m+1 := by simp [sourceSize,sourceTrialLength,q,mod0]
    have e : (n:ℝ)=2*(m+1:ℝ) := by exact_mod_cast (show n=2*(m+1) by omega)
    simp only [len, Nat.add_sub_cancel, Nat.cast_add_one, e]
    exact equal_lengths_bound k m t
  · have mod1 : n%2=1 := by omega
    have len0 : sourceSize n 0=m+2 := by simp [sourceSize,sourceTrialLength,q,mod1]
    have len1 : sourceSize n 1=m+1 := by simp [sourceSize,sourceTrialLength,q,mod1]
    have e : (n:ℝ)=2*m+3 := by exact_mod_cast (show n=2*m+3 by omega)
    have c2 : ((m+2:ℕ):ℝ) = (m:ℝ)+2 := by norm_num
    simp only [len0,len1,show m+2-1=m+1 by omega,Nat.add_sub_cancel,c2,Nat.cast_add_one,e]
    exact ragged_lengths_bound k m t ht

theorem true_cost_first_two_odd (n k : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) (2*k+1)) 1 (by decide) : ℝ)) ≤ n*psi 2 (2*k+1) :=
  lastCost_le_of_pair_comparison n k (all_pair_comparison n k)

/-- Actual cost on a uniform permutation with no length or magnitude condition. -/
theorem true_cost_first_two (n g : ℕ) (hc : Nat.Coprime 2 g) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p 2) g) 1 (by decide) : ℝ)) ≤ n*psi 2 g := by
  obtain ⟨k,rfl⟩ := Nat.coprime_two_left.mp hc
  exact true_cost_first_two_odd n k

end Shellsort.JK.Certified.TwoFirst
end
