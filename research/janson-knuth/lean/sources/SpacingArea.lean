import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The area between two unnormalised empirical CDFs is the sum of the
distances between their sorted locations. In the circle argument one sequence
lists the clockwise distances from a fixed pivot and the second the grid
thresholds j/h for j=1,...,h-1. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Spacing

def step (a x : ℝ) : ℝ := if a ≤ x then 1 else 0

private theorem sum_step_gap_of_nested {m : ℕ} (a b : Fin m → ℝ) (x : ℝ)
    (hn : ∀ i, a i ≤ x → b i ≤ x) :
    |(∑ i, step (a i) x) - ∑ i, step (b i) x| =
      ∑ i, |step (a i) x - step (b i) x| := by
  have hi (i : Fin m) : step (a i) x ≤ step (b i) x := by
    by_cases ha : a i ≤ x
    · simp [step, ha, hn i ha]
    · by_cases hb : b i ≤ x <;> simp [step, ha, hb]
  have hs : (∑ i, step (a i) x) ≤ ∑ i, step (b i) x :=
    Finset.sum_le_sum fun i _ => hi i
  rw [abs_of_nonpos (sub_nonpos.mpr hs)]
  calc
    _ = ∑ i, (step (b i) x - step (a i) x) := by rw [Finset.sum_sub_distrib]; ring
    _ = _ := Finset.sum_congr rfl fun i _ => by
      rw [abs_of_nonpos (sub_nonpos.mpr (hi i))]
      ring

/-- At each threshold, the crossing indicators have a common sign because
the two sets of successful ranks are initial segments. -/
theorem split_cdf_gap {m : ℕ} {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b)
    (x : ℝ) :
    |(∑ i, step (a i) x) - ∑ i, step (b i) x| =
      ∑ i, |step (a i) x - step (b i) x| := by
  by_cases hn : ∀ i, a i ≤ x → b i ≤ x
  · exact sum_step_gap_of_nested a b x hn
  · push Not at hn
    obtain ⟨i, hai, hbi⟩ := hn
    have rev (j : Fin m) (hj : b j ≤ x) : a j ≤ x := by
      rcases le_total j i with hji | hij
      · exact (ha hji).trans hai
      · exact (not_lt_of_ge ((hb hij).trans hj) hbi).elim
    simpa only [abs_sub_comm] using sum_step_gap_of_nested b a x rev

private theorem step_gap_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun x => |step a x - step b x|) = (Set.Ico a b).indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases ha : a ≤ x
  · by_cases hb : b ≤ x
    · simp [step, ha, hb, Set.indicator, not_lt.mpr hb]
    · simp [step, ha, hb, Set.indicator, lt_of_not_ge hb]
  · have hb : ¬ b ≤ x := fun h => ha (hab.trans h)
    simp [step, ha, hb, Set.indicator]

private theorem step_gap (a b : ℝ) :
    (fun x => |step a x - step b x|) =
      (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) := by
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab, max_eq_right hab] using step_gap_of_le hab
  · simpa only [abs_sub_comm, min_eq_right hba, max_eq_left hba] using step_gap_of_le hba

private theorem integrable_step_gap (a b : ℝ) :
    Integrable (fun x => |step a x - step b x|) := by
  rw [step_gap, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp [Real.volume_Ico])

private theorem area_step_gap (a b : ℝ) :
    (∫ x, |step a x - step b x|) = |a-b| := by
  rw [step_gap, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (min_le_max (a := a) (b := b)), smul_eq_mul, mul_one]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]

/-- For sorted locations, with arbitrary ties allowed, the whole CDF area
agrees with the sorted matching formula. -/
theorem area_sorted_cdf_gap {m : ℕ} {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b) :
    (∫ x, |(∑ i, step (a i) x) - ∑ i, step (b i) x|) = ∑ i, |a i - b i| := by
  simp_rw [split_cdf_gap ha hb]
  rw [integral_finsetSum _ (fun i _ => integrable_step_gap (a i) (b i))]
  exact Finset.sum_congr rfl fun i _ => area_step_gap (a i) (b i)

end Shellsort.JK.Spacing
