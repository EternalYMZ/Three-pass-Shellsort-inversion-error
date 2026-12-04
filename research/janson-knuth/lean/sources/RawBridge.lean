import PhysicalRows

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families.Parity

theorem rawDeleted_as_erase {m : ℕ} (s : Fin m → Pair) (F : Test) (x : ℝ) :
    rawDeleted (List.ofFn s) F x =
    ∑ i : Fin m, ((s i).2 : ℝ)*rawFull ((List.ofFn s).eraseIdx i.val) F x := by
  induction m generalizing x with
  | zero => simp [rawDeleted]
  | succ m ih =>
    rw [List.ofFn_succ,rawDeleted,Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ, rawFull]
    congr 1
    simp only [step, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem erase_ofFn {α : Type*} {m : ℕ} (s : Fin (m+1) → α) (o : Fin (m+1)) :
    (List.ofFn s).eraseIdx o.val = List.ofFn (fun j : Fin m => s (o.succAbove j)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, o.isLt]
  · intro j hleft hright
    have hm : j < m := by simpa using hright
    let k : Fin m := ⟨j,hm⟩
    by_cases hj : j < o.val
    · rw [List.getElem_eraseIdx_of_lt hleft hj, List.getElem_ofFn, List.getElem_ofFn]
      exact congrArg s (Fin.succAbove_of_castSucc_lt o k hj).symm
    · rw [List.getElem_eraseIdx_of_ge hleft (by omega), List.getElem_ofFn, List.getElem_ofFn]
      exact congrArg s (Fin.succAbove_of_le_castSucc o k (le_of_not_gt hj)).symm

/-- The physical absolute charge is half the absolute value of the signed test. -/
theorem tupleFull_as_abs {m : ℕ} (p : Fin m → ℝ) :
    tupleFull p (fun x => |x|) 0 =
      2*mean (productWeight fun s => bernoulliWeight (p s)) (fun z => |(bitCount z:ℝ)-(m:ℝ)/2|) := by
  unfold tupleFull mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [zero_add,signedSum_as_count,show 2*(bitCount z:ℝ)-m=2*((bitCount z:ℝ)-(m:ℝ)/2) by ring, abs_mul]
  norm_num
  ring

/-- Direct per-label deletion, in the same Fin order used in the conditional physical model. -/
theorem all_deleted_means {m : ℕ} (s : Fin (m+1) → Pair) :
    rawDeleted (List.ofFn s) (fun x => |x|) 0 =
      ∑ o : Fin (m+1), (s o).2 * (2*mean (productWeight (fun j : Fin m =>
        bernoulliWeight (s (o.succAbove j)).1)) (fun z => |(bitCount z : ℝ)-(m:ℝ)/2|)) := by
  rw [rawDeleted_as_erase]
  apply Finset.sum_congr rfl
  intro o _
  rw [erase_ofFn,rawFull_ofFn, tupleFull_as_abs]

private theorem benchmark_fair_replicate (r : ℕ) (F : Test) :
    benchmark r F = rawFull (List.replicate (2*r) ((1/2:ℝ),0)) F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega, List.replicate_succ, List.replicate_succ, rawFull, rawFull, ←ih]
    rfl

theorem fair_as_reference (r : ℕ) : benchmark r (fun x => |x|) 0 = 2*referenceArc (2*r+1) 2 1 := by
  rw [benchmark_fair_replicate]
  have eq : List.replicate (2*r) ((1/2:ℝ),0) =
      List.ofFn (fun _ : Fin (2*r) => ((1/2:ℝ),0)) := by simp
  rw [eq, rawFull_ofFn, tupleFull_as_abs]
  have div : (2*r+1)*1/2 = r := by omega
  have ref : referenceArc (2*r+1) 2 1 = mean
      (productWeight (fun _ : Fin (2*r) => bernoulliWeight (1/2))) (fun z => |(bitCount z:ℝ)-r|) := by
    unfold referenceArc
    rw [div]
    rfl
  rw [ref]
  have e : ((2*r:ℕ):ℝ)/2 = r := by push_cast; ring
  rw [e]

end Shellsort.JK.Families.Parity

