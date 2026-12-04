import IntegerWidth
import Mathlib.Algebra.BigOperators.Fin

/-! The raw slot version starts with every labelled phase slot and an
arbitrary choice of pivot. The interval includes its right endpoint.
At equal slots the positive circular distance is the full period. -/

noncomputable section
open scoped BigOperators
open Shellsort.JK.Spacing

namespace Shellsort.JK.IntegerWidth

/-- Positive clockwise distance between residue slots, in units of one slot. -/
def distance {g : ℕ} (o s : Fin g) : ℕ :=
  if o.val < s.val then s.val - o.val else s.val + g - o.val

@[simp] theorem distance_self {g : ℕ} (o : Fin g) : distance o o = g := by
  simp [distance]

theorem distance_bounds {g : ℕ} (o s : Fin g) : distance o s ∈ Finset.Icc 1 g := by
  apply Finset.mem_Icc.mpr
  have ho := o.isLt
  have hs := s.isLt
  dsimp [distance]
  split <;> omega

/-- The literal clockwise arc on residue representatives, split at the wrap
point. This definition only tests physical endpoints and never sorts. -/
def arc {g : ℕ} (o s : Fin g) (w : ℕ) : Prop :=
  if o.val+w < g then o.val < s.val ∧ s.val ≤ o.val+w
  else o.val < s.val ∨ s.val ≤ o.val+w-g

theorem distance_le_iff_arc {g w : ℕ} (o s : Fin g) :
    distance o s ≤ w ↔ arc o s w := by
  have ho := o.isLt
  have hs := s.isLt
  have hlong : (s.val + g - o.val) + o.val = s.val + g := Nat.sub_add_cancel (by omega)
  by_cases h : o.val < s.val
  · have hshort := Nat.sub_add_cancel h.le
    by_cases he : o.val+w < g
    · simp [distance, arc, h, he]; omega
    · have hwrap := Nat.sub_add_cancel (le_of_not_gt he)
      simp [distance, arc, h, he]; omega
  · by_cases he : o.val+w < g
    · simp [distance, arc, h, he]; omega
    · have hwrap := Nat.sub_add_cancel (le_of_not_gt he)
      simp [distance, arc, h, he]; omega

def hits {m g : ℕ} (x : Fin (m+1) → Fin g) (o : Fin (m+1)) (w : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => i ≠ o ∧ arc (x o) (x i) w)).card

/-- Label the nonpivot sources using the increasing injection that skips o. -/
def distances {m g : ℕ} (x : Fin (m+1) → Fin g) (o : Fin (m+1)) : Fin m → ℕ :=
  fun j => distance (x o) (x (o.succAbove j))

/-- Counting the physical arc over all labels except the pivot coincides with
thresholding the positive cyclic distances of the remaining labels. -/
theorem hits_eq_count {m g w : ℕ} (x : Fin (m+1) → Fin g) (o : Fin (m+1)) :
    hits x o w = count (distances x o) w := by
  classical
  have phys : hits x o w = ∑ i : Fin (m+1), if i ≠ o ∧ arc (x o) (x i) w then (1:ℕ) else 0 := by
    simp [hits]
  rw [phys, Fin.sum_univ_succAbove _ o]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
  calc
    _ = ∑ i : Fin m, if distances x o i ≤ w then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hk : o.succAbove i ≠ o := Fin.succAbove_ne _ _
      simp [hk, distances, distance_le_iff_arc]
    _ = _ := by simp [count]

/-- Physical pivot cost on every integer width, including the floored baseline. -/
def pivotScore {m g : ℕ} (x : Fin (m+1) → Fin g) (o : Fin (m+1)) : ℝ :=
  (∑ w ∈ Finset.Ico 1 g, |(hits x o w : ℝ) - ((m+1)*w/g : ℕ)|) / g

/-- Full finite statement for arbitrary raw (possibly repeated) slot positions.
It holds even when the number of sources and number of slots share factors. -/
theorem physical_pivot_score {m g : ℕ} (hg : 0 < g)
    (x : Fin (m+1) → Fin g) (o : Fin (m+1)) :
    pivotScore x o =
      (∑ i : Fin m, |(ordered (distances x o) i : ℝ) -
        (target (m+1) g i : ℝ)|) / g := by
  have e := score_eq_ordered_distances (h := m+1) (by omega) hg (distances x o)
    (fun i => distance_bounds (x o) (x (o.succAbove i)))
  calc
    _ = score (h := m+1) g (distances x o) := by
      unfold pivotScore score
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      rw [hits_eq_count]
    _ = _ := e

/-- Real-floor/real-ceiling form of the original charged expression. All inputs
are raw slots, so the result applies to every joint law on those slots. -/
theorem physical_floor_ceiling {m g : ℕ} (hg : 0 < g)
    (x : Fin (m+1) → Fin g) (o : Fin (m+1)) :
    (∑ w ∈ Finset.Ico 1 g, |(hits x o w : ℝ) - (⌊((m+1 : ℕ) : ℝ) * w / g⌋₊ : ℝ)|) / g =
      (∑ i : Fin m, |(ordered (distances x o) i : ℝ) -
        (⌈(g : ℝ) * (i.val+1) / ((m+1 : ℕ) : ℝ)⌉₊ : ℝ)|) / g := by
  calc
    _ = pivotScore x o := by simp only [pivotScore, floor_baseline]
    _ = _ := by
      rw [physical_pivot_score hg x o]
      apply congrArg (fun s : ℝ => s / g)
      apply Finset.sum_congr rfl
      intro i _
      rw [target_real_ceil (by omega)]

end Shellsort.JK.IntegerWidth

