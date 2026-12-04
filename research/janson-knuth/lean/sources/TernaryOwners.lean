import TernaryWidths

noncomputable section
open Finset
open scoped BigOperators
namespace Shellsort.JK.ThreePhase

theorem omitted_count_mean {L : ℕ} (slot : Fin L) (t : ℝ) (F : ℕ→ℝ) :
    mean (bernoulliVectorWeight t L) (fun z => F (ownerBitCount slot z)) =
      mean (bernoulliVectorWeight t (L-1)) (fun z => F (bitCount z)) := by
  cases L with
  | zero => exact Fin.elim0 slot
  | succ l =>
    have count (b : Bool) (z : Fin l→Bool) : ownerBitCount slot (slot.insertNth b z)=bitCount z := by
      unfold ownerBitCount bitCount
      rw [Fin.sum_univ_succAbove _ slot]
      simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]
    have weight (b : Bool) (z : Fin l→Bool) : bernoulliVectorWeight t (l+1) (slot.insertNth b z) =
      bernoulliWeight t b * bernoulliVectorWeight t l z := by
      unfold bernoulliVectorWeight productWeight
      rw [Fin.prod_univ_succAbove _ slot]
      simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    unfold mean
    rw [←(Fin.insertNthEquiv (fun _ : Fin (l+1) => Bool) slot).sum_comp]
    simp only [Fintype.sum_prod_type,Fin.insertNthEquiv_apply,weight,count,Fintype.sum_bool,
      bernoulliWeight,Bool.false_eq_true,ite_false,ite_true,Nat.add_one_sub_one]
    simp only [mul_assoc,←Finset.mul_sum]
    ring

theorem phase_average (L : ℕ) (t : ℝ) (s : ℕ) (F : Fin 3→ℝ) :
    mean (bernoulliVectorWeight t L) (fun z => F (color (s+bitCount z))) =
      ∑ j : Fin 3, residue t L (color s) j * F j := by
  let w := bernoulliVectorWeight t L
  calc _ = ∑ z, ∑ j : Fin 3, if color (s+bitCount z)=j then w z*F j else 0 := by simp [mean,w]
       _ = ∑ j : Fin 3, ∑ z, if color (s+bitCount z)=j then w z*F j else 0 := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro j _
         rw [←event_residue, eventMarginal, Finset.sum_mul]
         apply sum_congr rfl
         intro z _
         by_cases he : color (s+bitCount z)=j <;> simp [he,w]

def physicalLength (n h s : ℕ) := sourceTrialLength (n/h) (n%h) s

/-- True fixed-target conditional mean of the centered absolute cost. -/
def targetScore (n m : ℕ) (t : ℝ) (o : Fin (m+1)) (j : Fin 3) :=
  absoluteCost (fun l : Fin m =>
    let s := o.succAbove l
    residue t (physicalLength n (m+1) s.val) (color ((m+1)*s.val)) j) ((m+1)/3)

/-- One realized threshold shift, averaged over the owner row of length L
with the marked trial removed. -/
def markedShift (n m : ℕ) (t : ℝ) (o : Fin (m+1)) (shift : ℕ) :=
  ∑ j : Fin 3, residue t (physicalLength n (m+1) o.val-1) (color ((m+1)*o.val)) j *
    targetScore n m t o (color (j.val+shift))

theorem width_at_owner (n m : ℕ) (i : Fin n) (t : ℝ) (shift : ℕ) :
    let o := (positionChainEquiv n (m+1) (Nat.succ_pos m) i).1
    singleWidth m i t shift = markedShift n m t o shift := by
  let h := m+1
  let x := positionChainEquiv n h (Nat.succ_pos m) i
  let L := physicalLength n h x.1.val
  let f (j : Fin 3) := targetScore n m t x.1 (color (j.val+shift))
  have kernel (y : ℕ) : absoluteCost (singleProb i t y shift : Fin m→ℝ) (h/3) = f (color (h*x.1.val+y)) := by
    have e : color ((color (h*x.1.val+y)).val+shift) = color (h*x.1.val+y+shift) := by
      apply Fin.ext
      simp [color,Nat.mod_add_mod]
    simp only [f,e]
    rfl
  unfold singleWidth
  dsimp only
  change mean (bernoulliVectorWeight t L) (fun z => absoluteCost
    (singleProb i t (ownerBitCount x.2 z) shift : Fin m → ℝ) (h/3)) = _
  simp_rw [kernel]
  exact (omitted_count_mean (L:=L) x.2 t (fun y => f (color (h*x.1.val+y)))).trans
    (phase_average (L-1) t _ f)

theorem summing_owners (n m : ℕ) (F : Fin (m+1)→ℝ) :
    (∑ i : Fin n, F (positionChainEquiv n (m+1) (Nat.succ_pos m) i).1) =
      ∑ o : Fin (m+1), (physicalLength n (m+1) o.val:ℝ)*F o := by
  calc _ = ∑ v : ChainCoordinate n (m+1), F v.1 := (positionChainEquiv n (m+1) (Nat.succ_pos m)).sum_comp _
       _ = _ := by unfold ChainCoordinate; rw [Fintype.sum_sigma]; simp [physicalLength,nsmul_eq_mul]

/-- Average the two singleton targets for each actual owner before summing its
true number of physical pivot slots. -/
def conditionalScore (n m : ℕ) (t : ℝ) : ℝ :=
  ∑ o : Fin (m+1), (physicalLength n (m+1) o.val:ℝ) *
    ((markedShift n m t o 0 + markedShift n m t o 1)/2)

theorem executed_widths {n m : ℕ} (hc : Nat.Coprime (m+1) 3) (t : ℝ) :
    (∑ i : Fin n, (physicalArcAtThreshold m 3 1 i t (fun k => |(k:ℝ)-(((m+1)*1/3:ℕ):ℝ)|) +
      physicalArcAtThreshold m 3 2 i t (fun k => |(k:ℝ)-(((m+1)*2/3:ℕ):ℝ)|))) =
      2*conditionalScore n m t := by
  simp_rw [actual_width_one hc,actual_width_two hc,width_at_owner n m]
  rw [summing_owners n m (fun o=>markedShift n m t o 1+markedShift n m t o 0),conditionalScore,Finset.mul_sum]
  apply sum_congr rfl
  intro o _
  ring

end Shellsort.JK.ThreePhase
end
