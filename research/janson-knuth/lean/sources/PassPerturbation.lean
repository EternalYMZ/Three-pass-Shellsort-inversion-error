import IdleFirstF09
import Shellsort.PivotChainInversions
import Mathlib.Order.Interval.Finset.Fin

noncomputable section
namespace Shellsort.JK
open Finset
open scoped BigOperators

private theorem lower_count_le {n : ℕ} (p q : RankPlacement n) (S : Finset (Fin n))
    (fix : ∀ i ∉ S, q.symm i = p.symm i) (t g r : ℕ) :
    chainLowerCount (thresholdSet q t) g r ≤ chainLowerCount (thresholdSet p t) g r + S.card := by
  let A := fun v : RankPlacement n => (thresholdSet v t).filter (fun i => i.val%g=r)
  apply (card_le_card (show A q ⊆ A p ∪ S by
    intro i hi
    by_cases h : i∈S
    · exact mem_union_right _ h
    · apply mem_union_left
      simpa [A,thresholdSet,fix i h] using hi)).trans (card_union_le _ _)

/-- Changing the keys occupying a set of slots, before one genuine g-sort,
changes the number of subsequent ordinary shifts by at most 3ng|S|/2. -/
theorem one_pass_perturbation {n g : ℕ} (hg : 0<g) (p q : RankPlacement n)
    (S : Finset (Fin n)) (fix : ∀ i ∉ S, q.symm i = p.symm i) :
    2*gapInsertionCost (gapSort q g) 1 (by decide) ≤
      2*gapInsertionCost (gapSort p g) 1 (by decide) + 3*n*g*S.card := by
  let I := fun (v : RankPlacement n) (x : Fin n) (r : ℕ) => pivotChainInversions (gapSort v g) g r x
  have each (x : Fin n) (r : ℕ) (hr : r<g) :
      I q x r ≤ I p x r + (if p x∈S then n else 0) + 2*S.card := by
    by_cases changed : p x∈S
    · simp only [changed,ite_true]
      have cap : I q x r ≤ n := by
        change ((chainPositions n g r).filter _).card ≤ n
        exact (card_filter_le _ _).trans (by simpa using card_le_univ (chainPositions n g r))
      omega
    · simp only [changed,ite_false,add_zero]
      have pos : q x=p x := by
        have z := congrArg q (fix _ changed)
        simpa using z.symm
      have same (r : ℕ) : |(chainLowerCount (thresholdSet q x.val) g r:ℤ) -
          chainLowerCount (thresholdSet p x.val) g r| ≤ S.card := by
        have a := lower_count_le p q S fix x.val g r
        have b := lower_count_le q p S (fun i hi => (fix i hi).symm) x.val g r
        apply abs_le.mpr
        omega
      have aq := gapSort_pivotChainInversions q g r hg hr x
      have ap := gapSort_pivotChainInversions p g r hg hr x
      dsimp only at aq ap
      rw [pos] at aq
      have a := same ((p x).val%g)
      have b := same r
      simp only [Nat.cast_add] at aq ap
      rw [abs_le] at a b
      simp only [abs_eq_max_neg] at aq ap
      change pivotChainInversions _ _ _ _ ≤ pivotChainInversions _ _ _ _ + _
      omega
  have sum := sum_le_sum (s:=univ) (fun x _ =>
    sum_le_sum (s:=range g) (fun r hr => each x r (mem_range.mp hr)))
  have fiber : (∑ x : Fin n, (if p x∈S then n else 0)) = S.card*n := by
    rw [Equiv.sum_comp p (fun j => if j∈S then n else 0)]
    rw [← sum_filter]
    simp
  simp only [sum_add_distrib,sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,fiber,I,sum_pivotChainInversions_eq_twice_shifts _ _ hg,Nat.cast_id] at sum
  convert sum using 1
  ring

/-- With n=h+k, every slot strictly between the first k and last k
positions lies in a singleton h-chain. -/
theorem short_first_perturbation (h k g : ℕ) (hh : 0<h) (hg : 0<g) :
    meanLast (h+k) h g ≤ (h+k:ℕ)*(g*Real.sqrt ((h+k)/g:ℕ)/4 + 2*g + 3*g*k) := by
  by_cases zero : k=0
  · subst k
    simpa using idle_first_f09_bound (n:=h) (h:=h) (g:=g) le_rfl hg
  let left : Fin (h+k) := ⟨k,by omega⟩
  let right : Fin (h+k) := ⟨h,by omega⟩
  let S := Iio left ∪ Ici right
  have size : S.card ≤ 2*k := by
    have a := card_union_le (Iio left) (Ici right)
    simpa [S,Fin.card_Iio,Fin.card_Ici,left,right,two_mul] using a
  have key (p : RankPlacement (h+k)) (i : Fin (h+k)) (hi : i∉S) :
      (gapSort p h).symm i = p.symm i := by
    have edges : k ≤ i.val ∧ i.val < h := by
      simpa [S,Fin.lt_def,Fin.le_def,left,right,not_lt] using hi
    let x := (gapSort p h).symm i
    have rem := gapSort_preserves_residue p h x
    change ((gapSort p h) ((gapSort p h).symm i)).val%h=(p x).val%h at rem
    rw [Equiv.apply_symm_apply,Nat.mod_eq_of_lt edges.2] at rem
    have val : (p x).val=i.val := by
      by_cases small : (p x).val<h
      · simpa only [Nat.mod_eq_of_lt small] using rem.symm
      · have lo := Nat.mod_add_div (p x).val h
        have qpos : 1≤(p x).val/h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
        have prod := Nat.mul_le_mul_left h qpos
        have cap := (p x).isLt
        omega
    exact p.injective (by simpa [x] using (Fin.ext val : p x=i))
  let C := fun p : RankPlacement (h+k) => (gapInsertionCost (gapSort p g) 1 (by decide):ℝ)
  have point (p : RankPlacement (h+k)) :
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ) ≤ C p + (h+k:ℕ)*(3*g*k:ℕ) := by
    have a := one_pass_perturbation hg p (gapSort p h) S (key p)
    have b := Nat.mul_le_mul_left (3*(h+k)*g) size
    change _ ≤ (gapInsertionCost (gapSort p g) 1 (by decide):ℝ) + _
    exact_mod_cast (show gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) ≤
      gapInsertionCost (gapSort p g) 1 (by decide) + (h+k)*(3*g*k) by nlinarith only [a,b])
  apply (uniformAverage_mono _ _ point).trans
  rw [uniformAverage_add,uniformAverage_const]
  have old := idle_first_f09_bound (n:=h+k) (h:=h+k) (g:=g) le_rfl hg
  unfold meanLast at old
  simp_rw [gapSort_idle le_rfl] at old
  change uniformAverage C ≤ _ at old
  push_cast at old ⊢
  linarith only [old]

end Shellsort.JK
