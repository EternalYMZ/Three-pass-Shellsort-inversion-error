import Unanchoring
import PivotWidthArea

/-! Unanchoring the complete pivot- and width-integrated Janson–Knuth count
for a finite configuration of distinct points on the continuous circle. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Circular.Lift

variable {h : ℕ} (P : Shellsort.JK.Circular.Lift h)

theorem cut_at_point (hs : StrictMono P.pos) (i : ℕ) : P.cut (P.pos i) = i+1 := by
  have hl := (P.pos_le_iff i (P.pos i)).mp le_rfl
  have hu := (P.lt_pos_iff (i+1) (P.pos i)).mp (hs (by omega))
  omega

/-- The j+1-th successor distance in the normalized lift. -/
def successorDistance (i : ℕ) (j : Fin (h-1)) : ℝ :=
  P.pos (i+j.val+1) - P.pos i

theorem successor_monotone (i : ℕ) : Monotone (P.successorDistance i) := by
  intro j l hjl
  unfold successorDistance
  apply sub_le_sub_right
  apply P.monotone
  have z : j.val ≤ l.val := hjl
  omega

theorem successor_bounds (i : ℕ) (j : Fin (h-1)) :
    P.successorDistance i j ∈ Set.Icc (0:ℝ) 1 := by
  unfold successorDistance
  constructor
  · apply sub_nonneg.mpr
    exact P.monotone (by omega)
  · have hw := P.monotone (show i+j.val+1 ≤ i+h by omega)
    rw [P.period] at hw
    linarith

/-- The actual count in (y_i,y_i+p] is exactly the CDF of the h−1 ordered
successor distances, including when a successor is an arc endpoint. -/
theorem successor_steps_eq_count (hs : StrictMono P.pos) (i : ℕ)
    {p : ℝ} (hp : p ∈ Set.Ico (0:ℝ) 1) :
    (∑ j, Shellsort.JK.Spacing.step (P.successorDistance i j) p) =
      (P.arcCount (P.pos i) p : ℝ) := by
  let L := P.cut (P.pos i+p)
  let z := L-(i+1)
  have hlo : i+1 ≤ L := (P.cut_at_point hs i) ▸ P.cut_mono (by linarith [hp.1])
  have hup : L ≤ i+h := by
    apply (P.lt_pos_iff _ _).mp
    rw [P.period]
    linarith [hp.2]
  have hzle : z ≤ h-1 := by omega
  have hzc : P.arcCount (P.pos i) p = z := by
    dsimp only [z,L,arcCount]
    rw [P.cut_at_point hs i]
  have each (j : Fin (h-1)) : Shellsort.JK.Spacing.step (P.successorDistance i j) p =
      if j.val < z then (1:ℝ) else 0 := by
    have hm : P.successorDistance i j ≤ p ↔ j.val < z := by
      unfold successorDistance
      rw [sub_le_iff_le_add, add_comm p, P.pos_le_iff]
      change i+j.val+1 < L ↔ j.val < z
      omega
    simp only [Shellsort.JK.Spacing.step, hm]
  have filter : (Finset.range (h-1)).filter (fun j => j < z) = Finset.range z := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ j : Fin (h-1), if j.val < z then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun j _ => each j)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < z then (1:ℝ) else 0),
        Finset.sum_boole, filter, Finset.card_range, hzc]

/-- The anchored integral for a single actual pivot. -/
theorem single_pivot_actual_area (hh : 0 < h) (hs : StrictMono P.pos) (i : ℕ) :
    (∫ p in Set.Ico (0:ℝ) 1,
        |(P.arcCount (P.pos i) p : ℝ) - (⌊(h:ℝ)*p⌋ : ℝ)|) =
      ∑ j, |P.successorDistance i j - Shellsort.JK.Spacing.regularDistance h j| := by
  calc
    _ = ∫ p in Set.Ico (0:ℝ) 1, |(∑ j, Shellsort.JK.Spacing.step
          (P.successorDistance i j) p) - (⌊(h:ℝ)*p⌋ : ℝ)| := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro p hp
      simp only [P.successor_steps_eq_count hs i hp]
    _ = _ := Shellsort.JK.Spacing.pivot_width_area hh _ (P.successor_monotone i) (P.successor_bounds i)

/-- The h-pivot sum, integrated over all widths, equals twice the sum of
fixed-width unanchored deficit areas. This includes the full periodic seam,
the floor baseline, and both orientations counted at their own pivots. -/
theorem all_pivots_unanchored (hh : 0 < h) (hs : StrictMono P.pos) :
    (∑ i ∈ Finset.range h, ∫ p in Set.Ico (0:ℝ) 1,
        |(P.arcCount (P.pos i) p : ℝ) - (⌊(h:ℝ)*p⌋ : ℝ)|) =
      2 * ∑ j : Fin (h-1), ∫ x in Set.Ico (0:ℝ) 1,
        ((j.val+1 - P.arcCount x (Shellsort.JK.Spacing.regularDistance h j) : ℕ) : ℝ) := by
  simp_rw [P.single_pivot_actual_area hh hs]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1 ≤ h := by omega
  have he := P.centered_kth_area hh hj
  simpa only [successorDistance, Shellsort.JK.Spacing.regularDistance, Nat.add_assoc,
    Nat.cast_add, Nat.cast_one] using he

end Shellsort.JK.Circular.Lift

