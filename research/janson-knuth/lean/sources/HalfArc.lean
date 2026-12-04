import TwoFirstGeometry

/-! Odd-cycle distances as autocorrelations of one short interval. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Certified.TwoFirst
open Finset

def halfArc (k : ℕ) : Finset (Cycle k) := univ.filter (fun x => x.val<k)

def overlap (k : ℕ) (z : Cycle k) : ℕ :=
  (univ.filter (fun x : Cycle k => x.val<k ∧ (x+z).val<k)).card

theorem overlap_intersection (k : ℕ) (z : Cycle k) :
    overlap k z = ((halfArc k) ∩ (halfArc k).image (fun x => x+z)).card := by
  apply card_bij (fun x _ => x+z)
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.2⟩, mem_image.mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h.1⟩,rfl⟩⟩
  · intro x _ y _ he
    exact add_right_cancel he
  · intro y hy
    obtain ⟨yA,trans⟩ := mem_inter.mp hy
    obtain ⟨x,xA,xy⟩ := mem_image.mp trans
    exact ⟨x,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp xA).2,
      xy ▸ (mem_filter.mp yA).2⟩,xy⟩

theorem overlap_neg (k : ℕ) (z : Cycle k) : overlap k (-z) = overlap k z := by
  apply card_bij (fun x _ => x+(-z))
  · intro x hx
    obtain ⟨a,b⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,b,by simpa only [neg_add_cancel_right] using a⟩
  · intro x _ y _ he
    exact add_right_cancel he
  · intro y hy
    obtain ⟨a,b⟩ := (mem_filter.mp hy).2
    exact ⟨y+z, mem_filter.mpr ⟨mem_univ _,b,by simpa using a⟩, by simp⟩

private theorem card_prefix (k j : ℕ) (hj : j ≤ 2*k+1) :
    (univ.filter (fun x : Cycle k => x.val<j)).card = j := by
  calc
    _ = (range j).card := by
      apply card_bij (fun x _ => x.val)
      · intro x hx
        exact mem_range.mpr (mem_filter.mp hx).2
      · intro x _ y _ he
        simpa only [ZMod.natCast_zmod_val] using congrArg (fun m : ℕ => (m : Cycle k)) he
      · intro y hy
        have hyj := mem_range.mp hy
        have hval : (y : Cycle k).val = y := ZMod.val_natCast_of_lt (by omega)
        exact ⟨(y : Cycle k), mem_filter.mpr ⟨mem_univ _,by rw [hval]; exact hyj⟩,hval⟩
    _ = j := card_range j

theorem overlap_small (k j : ℕ) (hj : j ≤ k) : overlap k (j : Cycle k) = k-j := by
  have eje : (univ.filter (fun x : Cycle k => x.val<k ∧ (x+(j:Cycle k)).val<k)) =
      univ.filter (fun x : Cycle k => x.val<k-j) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    by_cases hx : x.val<k
    · have hv : (x+(j:Cycle k)).val = x.val+j := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : j<2*k+1), Nat.mod_eq_of_lt (by omega)]
      rw [hv]
      omega
    · omega
  unfold overlap
  rw [eje, card_prefix k (k-j) (by omega)]

theorem circle_add_overlap (k : ℕ) (z : Cycle k) : circle k z + overlap k z = k := by
  have small (s : ℕ) (hs : s ≤ k) : circle k (s:Cycle k)+overlap k (s:Cycle k)=k := by
    rw [circle_small k s hs, overlap_small k s hs]
    omega
  by_cases h : z.val≤k
  · simpa only [ZMod.natCast_zmod_val] using small z.val h
  · have hv : (-z).val ≤ k := by
      rw [ZMod.neg_val]
      split <;> omega
    simpa only [ZMod.natCast_zmod_val, circle_neg, overlap_neg] using small (-z).val hv

theorem overlap_indicator (k : ℕ) (z : Cycle k) :
    (overlap k z : ℝ) = ∑ x : Cycle k, (if x.val<k then (1:ℝ) else 0) *
      (if (x+z).val<k then (1:ℝ) else 0) := by
  have hf : (overlap k z : ℝ) =
      ∑ x : Cycle k, if x.val<k ∧ (x+z).val<k then (1:ℝ) else 0 := by
    simp [overlap]
  rw [hf]
  apply sum_congr rfl
  intro x _
  by_cases a : x.val<k <;> by_cases b : (x+z).val<k <;> simp [a,b]

theorem circle_indicator (k : ℕ) (z : Cycle k) :
    (circle k z : ℝ) = k - ∑ x : Cycle k, (if x.val<k then (1:ℝ) else 0) *
      (if (x+z).val<k then (1:ℝ) else 0) := by
  rw [← overlap_indicator]
  have h : (circle k z : ℝ) + (overlap k z : ℝ) = k := by exact_mod_cast circle_add_overlap k z
  linarith

end Shellsort.JK.Certified.TwoFirst
end
