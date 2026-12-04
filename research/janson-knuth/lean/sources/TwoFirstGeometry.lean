import PhysicalSubset
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! The executed two-source raw reward is an odd-cycle distance. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Certified.TwoFirst
open Finset

abbrev Cycle (k : ℕ) := ZMod (2*k+1)

def circle (k : ℕ) (z : Cycle k) : ℕ := min z.val (-z).val

theorem circle_neg (k : ℕ) (z : Cycle k) : circle k (-z) = circle k z := by
  simp [circle, min_comm]

theorem circle_small (k j : ℕ) (hj : j ≤ k) : circle k (j : Cycle k) = j := by
  have bound : j < 2*k+1 := by omega
  unfold circle
  rw [ZMod.neg_val, ZMod.val_natCast_of_lt bound]
  by_cases z : (j : Cycle k) = 0
  · have hz := congrArg ZMod.val z
    rw [ZMod.val_natCast_of_lt bound, ZMod.val_zero] at hz
    simp [hz]
  · rw [ite_eq_right z, min_eq_left (by omega)]

/-- Assign the zero endpoint to the last positive step. The zero-based first-hit
index is the ordinary representative of z+k. Its distance to k is cyclic distance. -/
theorem centered_val (k : ℕ) (z : Cycle k) :
    Nat.dist (z+(k:Cycle k)).val k = circle k z := by
  let a := (z+(k:Cycle k)).val
  have ea : (a:Cycle k) = z+k := ZMod.natCast_zmod_val _
  have ha : a < 2*k+1 := ZMod.val_lt _
  change Nat.dist a k = _
  rcases le_total k a with H | H
  · have eq : ((a-k:ℕ):Cycle k) = z := by rw [Nat.cast_sub H, ea]; ring
    rw [← eq, circle_small k (a-k) (by omega), Nat.dist_eq_sub_of_le_right H]
  · have eq : ((k-a:ℕ):Cycle k) = -z := by rw [Nat.cast_sub H,ea]; ring
    rw [← circle_neg, ← eq, circle_small k (k-a) (by omega), Nat.dist_eq_sub_of_le H]

private theorem coprime_two_odd (k : ℕ) : Nat.Coprime 2 (2*k+1) :=
  (Nat.coprime_two_right.mpr ⟨k,rfl⟩).symm

private theorem step_mem (k w base goal : ℕ) (z : Cycle k) (hw : w ≤ 2*k+1)
    (hp : (goal:Cycle k) = base + 2*(z+k+1)) :
    goal%(2*k+1) ∈ (range w).image (fun a => (base+2*(a+1))%(2*k+1)) ↔ (z+k).val < w := by
  let d := (z+(k:Cycle k)).val
  have ed : (d:Cycle k) = z+k := ZMod.natCast_zmod_val _
  have hd : d < 2*k+1 := ZMod.val_lt _
  have hit : (base+2*(d+1))%(2*k+1) = goal%(2*k+1) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [ed]
    exact hp.symm
  constructor
  · intro mem
    obtain ⟨a,aw,ae⟩ := mem_image.mp mem
    have aw' := mem_range.mp aw
    have m : (base+2+2*a)%(2*k+1) = (base+2+2*d)%(2*k+1) := by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]
        using ae.trans hit.symm
    have eq := (coprime_affine_mod_eq_iff 2 (2*k+1) (base+2) a d (coprime_two_odd k)).mp m
    rw [Nat.mod_eq_of_lt (by omega : a < 2*k+1), Nat.mod_eq_of_lt hd] at eq
    change d < w
    rwa [← eq]
  · intro hdw
    exact mem_image.mpr ⟨d, mem_range.mpr hdw, hit⟩

private theorem threshold_sum (k d : ℕ) (hd : d ≤ 2*k) :
    (∑ w ∈ (range (2*k+1)).erase 0, Nat.dist (if d<w then 1 else 0) (2*w/(2*k+1))) =
      Nat.dist d k := by
  let W := (range (2*k+1)).erase 0
  let P (w : ℕ) := min d k < w ∧ w ≤ max d k
  have targets (w : ℕ) (hw : w ∈ W) : 2*w/(2*k+1) = if k<w then 1 else 0 := by
    have h := mem_range.mp (mem_erase.mp hw).2
    split
    · apply Nat.div_eq_of_lt_le <;> omega
    · apply Nat.div_eq_of_lt
      omega
  have filt : W.filter P = Ioc (min d k) (max d k) := by
    ext w
    simp only [W, P, mem_filter, mem_erase, mem_range, mem_Ioc]
    omega
  calc
    _ = ∑ w ∈ W, if P w then 1 else 0 := by
      apply sum_congr rfl
      intro w hw
      rw [targets w hw]
      unfold P Nat.dist
      split_ifs <;> omega
    _ = (W.filter P).card := by simp
    _ = _ := by rw [filt, Nat.card_Ioc, Nat.dist_eq_max_sub_min]

/-- This is B1-B0 for an even original slot, and B0-B1-1 for an odd original slot.
The genuine tagged lower set automatically omits its own mark. -/
def displacement {n : ℕ} (k : ℕ) (i : Fin n) (B : Finset (Fin n)) : Cycle k :=
  if i.val%2=0 then (chainLowerCount B 2 1 : Cycle k)-chainLowerCount B 2 0
  else (chainLowerCount B 2 0 : Cycle k)-chainLowerCount B 2 1-1

theorem physical_arc_first_hit {n : ℕ} (k w : ℕ) (hw : w ≤ 2*k+1) (i : Fin n) (B : Finset (Fin n)) :
    taggedSubsetArcCount 2 (2*k+1) w i B =
      if (displacement k i B+k).val < w then 1 else 0 := by
  let b0 := chainLowerCount B 2 0
  let b1 := chainLowerCount B 2 1
  have mod0 : (2:Cycle k)*k+1 = 0 := by exact_mod_cast ZMod.natCast_self (2*k+1)
  by_cases ho : i.val%2=0
  · have hp : ((1+2*b1:ℕ):Cycle k) = (0+2*b0:ℕ) + 2*((b1:Cycle k)-b0+k+1) := by
      push_cast
      linear_combination -mod0
    have hit := step_mem k w (0+2*b0) (1+2*b1) ((b1:Cycle k)-b0) hw hp
    simp only [taggedSubsetArcCount, bitCount, Fin.sum_univ_two, ho, pivotArcHit, Fin.val_zero,
      Fin.val_one, ne_eq, not_true_eq_false, false_and,
      ite_false, one_ne_zero, not_false_eq_true, true_and, decide_eq_true_eq, zero_add,
      pivotArcSites, displacement, ite_true]
    simp only [zero_add, b0, b1] at hit
    split_ifs <;> first | rfl | tauto
  · have ho1 : i.val%2=1 := by omega
    have hp : ((0+2*b0:ℕ):Cycle k) = (1+2*b1:ℕ) + 2*((b0:Cycle k)-b1-1+k+1) := by
      push_cast
      linear_combination -mod0
    have hit := step_mem k w (1+2*b1) (0+2*b0) ((b0:Cycle k)-b1-1) hw hp
    simp only [taggedSubsetArcCount, bitCount, Fin.sum_univ_two, ho1, pivotArcHit, Fin.val_zero,
      Fin.val_one, ne_eq, not_true_eq_false, false_and,
      ite_false, zero_ne_one, not_false_eq_true, true_and, decide_eq_true_eq, add_zero,
      pivotArcSites, displacement, ite_false, one_ne_zero]
    simp only [zero_add, b0, b1] at hit
    simp only [zero_add]
    split_ifs <;> first | rfl | tauto

theorem pivotReward_circle {n : ℕ} (k : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    pivotReward 2 (2*k+1) i B = circle k (displacement k i B) := by
  let z := displacement k i B
  let d := (z+(k:Cycle k)).val
  have hd : d ≤ 2*k := by have e := ZMod.val_lt (z+(k:Cycle k)); omega
  calc
    _ = ∑ w ∈ (range (2*k+1)).erase 0, Nat.dist (if d<w then 1 else 0) (2*w/(2*k+1)) := by
      apply sum_congr rfl
      intro w hw
      rw [physical_arc_first_hit k w (mem_range.mp (mem_erase.mp hw).2).le i B]
    _ = Nat.dist d k := threshold_sum k d hd
    _ = _ := centered_val k z

end Shellsort.JK.Certified.TwoFirst
end
