import AllPivots

/-! Build the periodic lift from an arbitrary sorted finite configuration
in the fixed half-open unit interval [0,1). -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Circular

/-- Periodic extension by Euclidean division of the zero-based label. -/
def extend {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ) (i : ℕ) : ℝ :=
  ((i / h : ℕ) : ℝ) + a ⟨i % h, Nat.mod_lt i hh⟩

theorem extend_base {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ) (i : Fin h) :
    extend hh a i.val = a i := by
  unfold extend
  rw [Nat.div_eq_of_lt i.isLt, Nat.cast_zero, zero_add]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem extend_period {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ) (i : ℕ) :
    extend hh a (i+h) = extend hh a i + 1 := by
  unfold extend
  simp only [Nat.add_div_right i hh, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
  ring

/-- Each lifted block retains the original strict order; a point in a later
block is larger even when the first point is positive. -/
theorem extend_strictMono {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ)
    (ha : StrictMono a) (hb : ∀ i, a i ∈ Set.Ico (0:ℝ) 1) :
    StrictMono (extend hh a) := by
  intro i j hij
  have hq : i / h ≤ j / h := Nat.div_le_div_right hij.le
  unfold extend
  rcases lt_or_eq_of_le hq with hlt | heq
  · have hq' : ((i / h : ℕ) : ℝ) + 1 ≤ ((j / h : ℕ) : ℝ) := by
      exact_mod_cast (show i / h + 1 ≤ j / h by omega)
    linarith [(hb ⟨i%h, Nat.mod_lt i hh⟩).2, (hb ⟨j%h, Nat.mod_lt j hh⟩).1]
  · have hi := Nat.mod_add_div i h
    have hj := Nat.mod_add_div j h
    rw [heq] at hi
    have he : (⟨i%h, Nat.mod_lt i hh⟩ : Fin h) < ⟨j%h, Nat.mod_lt j hh⟩ := by
      change i % h < j % h
      omega
    rw [heq]
    linarith [ha he]

def ofBlock {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ) (ha : StrictMono a)
    (hb : ∀ i, a i ∈ Set.Ico (0:ℝ) 1) : Lift h where
  pos := extend hh a
  monotone := (extend_strictMono hh a ha hb).monotone
  base i hi := by simpa only [extend_base hh a (⟨i,hi⟩ : Fin h)] using hb ⟨i,hi⟩
  period := extend_period hh a

/-- Complete identity for every sorted list of distinct circle coordinates
in the fixed interval. No sample-dependent choice of origin is required. -/
theorem finite_configuration_unanchored {h : ℕ} (hh : 0 < h) (a : Fin h → ℝ)
    (ha : StrictMono a) (hb : ∀ i, a i ∈ Set.Ico (0:ℝ) 1) :
    let P := ofBlock hh a ha hb
    (∑ i : Fin h, ∫ p in Set.Ico (0:ℝ) 1,
      |(P.arcCount (a i) p : ℝ) - (⌊(h:ℝ)*p⌋ : ℝ)|) =
      2 * ∑ j : Fin (h-1), ∫ x in Set.Ico (0:ℝ) 1,
        ((j.val+1 - P.arcCount x (Shellsort.JK.Spacing.regularDistance h j) : ℕ) : ℝ) := by
  let P := ofBlock hh a ha hb
  have hs : StrictMono P.pos := extend_strictMono hh a ha hb
  have e := P.all_pivots_unanchored hh hs
  rw [← Fin.sum_univ_eq_sum_range] at e
  have hp (i : Fin h) : P.pos i.val = a i := extend_base hh a i
  simpa only [hp] using e

end Shellsort.JK.Circular

