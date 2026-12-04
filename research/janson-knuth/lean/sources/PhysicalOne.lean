import IdleGaps
import GroupMass
import AssembleOperators

namespace Shellsort.JK.ThreePhase.Grouping

theorem one_key_strict {h g : ℕ} (hh : 2≤h) (hg : 2≤g) :
    meanLast 1 h g < (1:ℝ)*psi h g := by
  rw [meanLast_idle (by omega) (by omega)]
  have pos : 2 ≤ (min h g : ℕ) := le_min hh hg
  have prec : (2:ℝ) ≤ (min h g : ℕ) := by exact_mod_cast pos
  have low := psi_ge_quarter_min hh hg
  norm_num
  linarith

/-- In the residual-singleton case the only missing strict-block comparison
belongs to an already strictly settled array of size one. -/
theorem singleton_strict_or_block {n h : ℕ} (hn : 0<n) (hh : 2≤h)
    (hs : (residual n h).length=1) :
    0<longSlots n h ∨ 0<shortSlots n h ∨ meanLast n h 3 < (n:ℝ)*psi h 3 := by
  rcases positive_triple_or_one hn hh hs with long | short | eq
  · exact Or.inl long
  · exact Or.inr (Or.inl short)
  · subst n
    exact Or.inr (Or.inr (one_key_strict hh (by decide)))

theorem positive_length_of_slots {n h : ℕ} (bound : 0<longSlots n h ∨ 0<shortSlots n h) :
    ∃ L ∈ lengths n h, 0<L := by
  rcases bound with long | short
  · have count : n%h/3≠0 := by
      intro zero
      simp [longSlots,zero] at long
    refine ⟨n/h+1,List.mem_append_left _ ?_,Nat.succ_pos _⟩
    exact List.mem_replicate.mpr ⟨count,rfl⟩
  · have count : (h-n%h)/3≠0 := by
      intro zero
      simp [shortSlots,zero] at short
    have nz : n/h≠0 := by
      intro zero
      simp [shortSlots,zero] at short
    refine ⟨n/h,List.mem_append_right _ ?_,Nat.pos_of_ne_zero nz⟩
    exact List.mem_replicate.mpr ⟨count,rfl⟩

theorem singleton_strict_or_positive_length {n h : ℕ} (hn : 0<n) (hh : 2≤h)
    (hs : (residual n h).length=1) :
    (∃ L ∈ lengths n h, 0<L) ∨ meanLast n h 3 < (n:ℝ)*psi h 3 := by
  rcases singleton_strict_or_block hn hh hs with long | short | done
  · exact Or.inl (positive_length_of_slots (Or.inl long))
  · exact Or.inl (positive_length_of_slots (Or.inr short))
  · exact Or.inr done

end Shellsort.JK.ThreePhase.Grouping
