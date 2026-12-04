import SpacingArea

/-! Specialisation of the sorted CDF formula to the h−1 clockwise distances
from one pivot, with the Janson–Knuth floor baseline on widths 0 ≤ p < 1. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Spacing

def regularDistance (h : ℕ) (i : Fin (h - 1)) : ℝ := ((i.val : ℝ) + 1) / h

theorem sum_regular_step {h : ℕ} (hh : 0 < h) {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i : Fin (h-1), step (regularDistance h i) p = (⌊(h : ℝ) * p⌋ : ℝ) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  let z := ⌊(h : ℝ) * p⌋.toNat
  have hz0 : 0 ≤ ⌊(h : ℝ) * p⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le hp.1)
  have hz : (z : ℤ) = ⌊(h : ℝ) * p⌋ := Int.toNat_of_nonneg hz0
  have hlim : ⌊(h : ℝ) * p⌋ < (h : ℤ) := by
    apply Int.floor_lt.mpr
    simpa using (mul_lt_mul_of_pos_left hp.2 hpos)
  have hzle : z ≤ h - 1 := by omega
  have each (i : Fin (h - 1)) : step (regularDistance h i) p =
      if i.val < z then (1 : ℝ) else 0 := by
    have hmem : regularDistance h i ≤ p ↔ i.val < z := by
      rw [regularDistance, div_le_iff₀ hpos, mul_comm p]
      have hl : ((i.val : ℤ) + 1) ≤ ⌊(h : ℝ) * p⌋ ↔
          ((i.val : ℝ) + 1) ≤ h * p := by simpa only [Int.cast_add, Int.cast_natCast,
            Int.cast_one] using (Int.le_floor (a := (h : ℝ) * p) (z := (i.val : ℤ)+1))
      rw [← hl]
      omega
    unfold step
    simp only [hmem]
  have hfilt : ((Finset.range (h-1)).filter (fun j => j < z)) = Finset.range z := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ i : Fin (h - 1), if i.val < z then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun i _ => each i)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < z then (1 : ℝ) else 0),
        Finset.sum_boole, hfilt, Finset.card_range]
      exact_mod_cast hz

/-- d lists the h−1 sorted clockwise distances from one pivot. Integrating the
actual interval counts against the JK floor target gives precisely the cost of
matching these distances to j/h. -/
theorem pivot_width_area {h : ℕ} (hh : 0 < h) (d : Fin (h - 1) → ℝ)
    (hd : Monotone d) (hb : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p in Set.Ico (0 : ℝ) 1, |(∑ i, step (d i) p) - (⌊(h : ℝ)*p⌋ : ℝ)|) =
      ∑ i, |d i - regularDistance h i| := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have hm : Monotone (regularDistance h) := by
    intro i j hij
    apply (div_le_div_iff_of_pos_right hr).mpr
    have hval : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have bounds (i : Fin (h - 1)) : regularDistance h i ∈ Set.Icc (0:ℝ) 1 := by
    unfold regularDistance
    refine ⟨by positivity, (div_le_one hr).mpr ?_⟩
    have hi : i.val + 1 ≤ h := by omega
    exact_mod_cast hi
  let gap (p : ℝ) := |(∑ i, step (d i) p) - ∑ i, step (regularDistance h i) p|
  calc
    _ = ∫ p in Set.Ico (0 : ℝ) 1, gap p := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro p hp
      simp only [gap, sum_regular_step hh hp]
    _ = ∫ p, gap p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_cases hz : p < 0
      · have ha (i : Fin (h-1)) : ¬d i ≤ p := not_le.mpr (hz.trans_le (hb i).1)
        have hc (i : Fin (h-1)) : ¬regularDistance h i ≤ p :=
          not_le.mpr (hz.trans_le (bounds i).1)
        simp [gap, step, ha, hc]
      · have hone : 1 ≤ p := by
          by_contra! hl
          exact hp ⟨le_of_not_gt hz, hl⟩
        have ha (i : Fin (h-1)) : d i ≤ p := (hb i).2.trans hone
        have hc (i : Fin (h-1)) : regularDistance h i ≤ p := (bounds i).2.trans hone
        simp [gap, step, ha, hc]
    _ = _ := area_sorted_cdf_gap hd hm

end Shellsort.JK.Spacing
