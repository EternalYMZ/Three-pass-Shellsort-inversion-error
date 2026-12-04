import GroupedBounds

namespace Shellsort.JK.ThreePhase.Grouping

/-- Regrouping counts every actual slot once, even for empty sources. -/
theorem assembled_weight (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3) :
    sourceWeight (stack (lengths n h) ++ residual n h)=n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have p : (physicalRows n (m+1)).Perm (stack (lengths n (m+1))++residual n (m+1)) := by
    rw [stack_lengths]
    exact canonical_partition _ _ hh hc
  exact (p.map Prod.fst).sum_eq.symm.trans (weight_physical n m)

theorem stack_zero_when_no_positive (ls : List ℕ) (none : ¬∃ L∈ls,0<L) (R : List Row) :
    sourceWeight (stack ls++R) = sourceWeight R := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    have L0 : L=0 := by
      by_contra! e
      exact none ⟨L,List.mem_cons_self, Nat.pos_of_ne_zero e⟩
    have rest : ¬∃ a∈ls,0<a := by
      rintro ⟨a,inside,pos⟩
      exact none ⟨a,List.mem_cons_of_mem _ inside,pos⟩
    change sourceWeight ((canonical L++stack ls)++R) = _
    rw [List.append_assoc,weight_cons_block,L0,ih rest]
    simp

/-- A nonempty physical input always has some eligible pivot in the
terminal rows or in a complete block. -/
theorem positive_residual_or_block (n h : ℕ) (hn : 0<n) (hh : 0<h) (hc : Nat.Coprime h 3) :
    0<sourceWeight (residual n h) ∨ ∃ L∈lengths n h,0<L := by
  by_cases block : ∃ L∈lengths n h,0<L
  · exact Or.inr block
  · left
    rwa [← stack_zero_when_no_positive (lengths n h) block,assembled_weight n h hh hc]

end Shellsort.JK.ThreePhase.Grouping
