import CompleteComparison
import G3ResidualMarked

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

def score (t : ℝ) (rows : List Row) (f : Test) :=
  ∑ j : Fin 3, marked (hit t j) (weight t j) rows f 0

def residualStrict (n h : ℕ) (t : ℝ) : Prop :=
  score t (residual n h) (fair (h-(residual n h).length) (charge h)) <
    (sourceWeight (residual n h):ℝ)*referenceArc h 3 1

theorem weight_cons_block (L : ℕ) (rows : List Row) :
    sourceWeight (canonical L++rows)=3*L+sourceWeight rows := by
  simp only [sourceWeight,canonical,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
  omega

/-- Induction keeps the trials already replaced by uniform colours in d.
Its strict part preserves a strict residual or any positive-length
complete block, including when other physical rows have no pivot slots. -/
theorem grouped_bounds (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (ls : List ℕ) (d : ℕ)
    (count : 3*ls.length+(residual n h).length+d=h) :
    let rows := stack ls++residual n h
    let actual := score t rows (fair d (charge h))
    let limit := (sourceWeight rows:ℝ)*referenceArc h 3 1
    actual≤limit ∧ (( (∃ L∈ls,0<L) ∨ residualStrict n h t) → actual<limit) := by
  induction ls generalizing d with
  | nil =>
    have D : d=h-(residual n h).length := by
      simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at count
      omega
    subst d
    constructor
    · exact real_residual_marked_le n h hh hc ht
    · rintro (⟨_,hem,_⟩|hr)
      · simp at hem
      · exact hr
  | cons L ls ih =>
    let R := residual n h
    let A := canonical L
    let S := stack ls++R
    let f := fair d (charge h)
    let u := 3*ls.length+d
    let ref := referenceArc h 3 1
    let left := ∑ j : Fin 3, marked (hit t j) (weight t j) A (full (hit t j) S f) 0
    let right := ∑ j : Fin 3, marked (hit t j) (weight t j) S (full (hit t j) A f) 0
    have number : 3+u+R.length=h := by
      simp only [List.length_cons] at count
      dsimp [u,R]
      omega
    have add (j : Fin 3) (x : ℕ) :
        full (hit t j) S f x ≤ full (hit t j) R (fair u (charge h)) x := by
      change full _ (stack ls++R) f x ≤ _
      rw [full_append,full_commute]
      apply full_mono _ (hit_unit ht j) R _ x
      intro y
      change full _ (stack ls) (fair d (charge h)) y ≤ fair (3*ls.length+d) (charge h) y
      rw [fair_add]
      exact stack_fair_le ht j ls (fair_convex _ (charge_convex h)) y
    have Acomp : left ≤ (∑ j : Fin 3, marked (hit t j) (weight t j) (canonical L)
        (full (hit t j) (residual n h) (fair u (charge h))) 0) :=
      Finset.sum_le_sum (fun j _ => marked_mono _ _ (hit_unit ht j) (weight_nonneg ht j) A (add j) 0)
    have left_le : left≤(3*(L:ℝ))*ref :=
      Acomp.trans (complete_marked_le n h u L hc number ht)
    have left_lt (pos : 0<L) : left<(3*(L:ℝ))*ref := by
      obtain ⟨l,H⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have e := complete_marked_strict n h u l hc number ht
      rw [H] at Acomp ⊢
      simpa only [Nat.cast_succ] using Acomp.trans_lt e
    have tail_le : right ≤ score t S (fair (3+d) (charge h)) := by
      apply Finset.sum_le_sum
      intro j _
      apply marked_mono _ _ (hit_unit ht j) (weight_nonneg ht j) S _ 0
      intro y
      rw [fair_add]
      exact canonical_le ht j L (fair_convex _ (charge_convex h)) y
    have next := ih (3+d) (by dsimp only [R] at number; dsimp [u] at number; omega)
    change score t S (fair (3+d) (charge h))≤(sourceWeight S:ℝ)*ref ∧ _ at next
    have decomp : score t (stack (L::ls)++R) f = left+right := by
      change score t ((canonical L++stack ls)++R) f = _
      simp only [score,List.append_assoc,marked_split (as:=canonical L) (bs:=stack ls++R),
        Finset.sum_add_distrib,left,right,A,S]
    have total : (sourceWeight (stack (L::ls)++R):ℝ)*ref =
        (3*(L:ℝ))*ref+(sourceWeight S:ℝ)*ref := by
      change (sourceWeight ((canonical L++stack ls)++R):ℝ)*ref=_
      rw [List.append_assoc,weight_cons_block]
      push_cast
      dsimp only [S]
      ring
    change score t (stack (L::ls)++R) f ≤ _ ∧ (_ → score t (stack (L::ls)++R) f < _)
    rw [decomp,total]
    constructor
    · exact add_le_add left_le (tail_le.trans next.1)
    · rintro (⟨a,ha,pa⟩|hr)
      · rcases List.mem_cons.mp ha with e|inside
        · subst a
          exact add_lt_add_of_lt_of_le (left_lt pa) (tail_le.trans next.1)
        · exact add_lt_add_of_le_of_lt left_le (tail_le.trans_lt (next.2 (Or.inl ⟨a,inside,pa⟩)))
      · exact add_lt_add_of_le_of_lt left_le (tail_le.trans_lt (next.2 (Or.inr hr)))

theorem physical_bounds (n m : ℕ) (hc : Nat.Coprime (m+1) 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    conditionalScore n m t≤(n:ℝ)*referenceArc (m+1) 3 1 ∧
    (((∃ L∈lengths n (m+1),0<L) ∨ residualStrict n (m+1) t) →
      conditionalScore n m t<(n:ℝ)*referenceArc (m+1) 3 1) := by
  let h := m+1
  let Z := stack (lengths n h)++residual n h
  have perm : (physicalRows n h).Perm Z := by
    dsimp [Z]
    rw [stack_lengths]
    exact canonical_partition n h (Nat.succ_pos m) hc
  have count : 3*(lengths n h).length+(residual n h).length+0=h := by
    have e := perm.length_eq
    simpa only [physicalRows,List.length_ofFn,Z,List.length_append,stack_length,Nat.add_zero] using e.symm
  have W : sourceWeight Z=n := by
    have e := (perm.map Prod.fst).sum_eq
    exact e.symm.trans (weight_physical n m)
  have phys : conditionalScore n m t=score t Z (charge h) := by
    rw [conditional_targets]
    exact Finset.sum_congr rfl (fun j _=> congrFun (marked_perm (hit t j) (weight t j) perm _) 0)
  have combined := grouped_bounds n h (Nat.succ_pos m) hc ht (lengths n h) 0 count
  change score t Z (charge h)≤(sourceWeight Z:ℝ)*referenceArc h 3 1 ∧
    (_→score t Z (charge h)<(sourceWeight Z:ℝ)*referenceArc h 3 1) at combined
  rwa [←phys,W] at combined

end Shellsort.JK.ThreePhase.Grouping
