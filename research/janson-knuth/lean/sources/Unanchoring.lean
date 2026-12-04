import CircularLift

/-! Integration over every cut of the circular lift. The two possible periodic
copies of each witness's start segment must both be counted. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Circular.Lift

private theorem segment_eq_indicator (a b : ℝ) :
    segment a b = (Set.Ico a b).indicator (fun _ => (1:ℝ)) := by
  funext x
  by_cases hx : a ≤ x ∧ x < b
  · simp [segment, hx, Set.indicator, Set.mem_Ico]
  · simp [segment, hx, Set.indicator, Set.mem_Ico]

private theorem integrableOn_segment (a b : ℝ) :
    IntegrableOn (segment a b) (Set.Ico (0:ℝ) 1) := by
  rw [segment_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (measure_ne_top _ _)

private theorem segment_mass (a b : ℝ) :
    (∫ x in Set.Ico (0:ℝ) 1, segment a b x) = max (min b 1 - max a 0) 0 := by
  rw [segment_eq_indicator, integral_indicator_const _ measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico, Set.Ico_inter_Ico,
    Real.volume_real_Ico, smul_eq_mul, mul_one]

private theorem segment_at_succ (a b : ℝ) :
    (fun x : ℝ => segment a b (x+1)) = segment (a-1) (b-1) := by
  funext x
  have he : (a ≤ x+1 ∧ x+1 < b) ↔ (a-1 ≤ x ∧ x < b-1) := by
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [segment, he]

/-- The two consecutive copies account for the whole witness length, even
at the seam, including the empty-segment case b ≤ a. -/
theorem recombine_segment {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b ≤ 2) :
    (∫ x in Set.Ico (0:ℝ) 1, segment a b (x+1)) +
    (∫ x in Set.Ico (0:ℝ) 1, segment (a+1) (b+1) (x+1)) = max (b-a) 0 := by
  simp_rw [segment_at_succ]
  simp only [add_sub_cancel_right, segment_mass]
  rw [min_eq_left (show b-1 ≤ 1 by linarith),
    max_eq_right (show a-1 ≤ 0 by linarith), max_eq_left ha, sub_zero]
  rcases le_total b 1 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, max_eq_left (sub_nonneg.mpr ha'),
      max_eq_left (sub_nonneg.mpr (ha'.trans h))]
    ring

variable {h : ℕ} (P : Shellsort.JK.Circular.Lift h)

/-- For any arc width in [0,1], sum the stop losses of cyclic successor
distances or integrate the occupancy deficit of the arc: the results agree.
Nat subtraction implements the positive part for counts. -/
theorem integrated_stopLoss {k : ℕ} (hk : k ≤ h) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∫ x in Set.Ico (0:ℝ) 1, ((k - P.arcCount x v : ℕ) : ℝ)) =
    ∑ i ∈ Finset.range h, max (P.pos (i+k) - P.pos i - v) 0 := by
  let witness (i : ℕ) (x : ℝ) := segment (P.pos i) (P.pos (i+k)-v) (x+1)
  have integrable_witness (i : ℕ) : IntegrableOn (witness i) (Set.Ico (0:ℝ) 1) := by
    dsimp [witness]
    rw [segment_at_succ]
    apply integrableOn_segment
  calc
    _ = ∫ x in Set.Ico (0:ℝ) 1, ∑ i ∈ Finset.range (2*h), witness i x := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      exact (P.witness_count hk hx hv.1).symm
    _ = ∑ i ∈ Finset.range (2*h), ∫ x in Set.Ico (0:ℝ) 1, witness i x :=
      integral_finsetSum _ (fun i _ => integrable_witness i)
    _ = ∑ i ∈ Finset.range h, ((∫ x in Set.Ico (0:ℝ) 1, witness i x) +
          (∫ x in Set.Ico (0:ℝ) 1, witness (i+h) x)) := by
      rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm h i]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have bound_i : i < h := Finset.mem_range.mp hi
      have ha := (P.base i bound_i).1
      have hb := (P.base i bound_i).2.le
      have hc : P.pos (i+k) - v ≤ 2 := by
        by_cases hshort : i+k < h
        · linarith [(P.base (i+k) hshort).2, hv.1]
        · have he : i+k-h+h = i+k := by omega
          have hm := (P.base (i+k-h) (by omega)).2
          rw [← he, P.period]
          linarith [hv.1]
      dsimp only [witness]
      rw [show i+h+k = (i+k)+h by omega, P.period i, P.period (i+k),
        show P.pos (i+k)+1-v = (P.pos (i+k)-v)+1 by ring, recombine_segment ha hb hc,
        show P.pos (i+k)-v-P.pos i = P.pos (i+k)-P.pos i-v by ring]

/-- The sum of absolute deviations of kth successor distances at their exact
center k/h equals twice the integrated arc deficit. -/
theorem centered_kth_area (hh : 0 < h) {k : ℕ} (hk : k ≤ h) :
    (∑ i ∈ Finset.range h, |P.pos (i+k) - P.pos i - (k:ℝ)/h|) =
      2 * ∫ x in Set.Ico (0:ℝ) 1, ((k - P.arcCount x ((k:ℝ)/h) : ℕ) : ℝ) := by
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  have hv : (k:ℝ)/h ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hr).mpr (by exact_mod_cast hk)⟩
  rw [P.integrated_stopLoss hk hv]
  let d (i : ℕ) := P.pos (i+k) - P.pos i - (k:ℝ)/h
  have zero : ∑ i ∈ Finset.range h, d i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, P.sum_k_distances]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  change (∑ i ∈ Finset.range h, |d i|) = 2 * ∑ i ∈ Finset.range h, max (d i) 0
  calc
    _ = ∑ i ∈ Finset.range h, (2 * max (d i) 0 - d i) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total (d i) 0 with h₁ | h₁
      · rw [abs_of_nonpos h₁, max_eq_right h₁]; ring
      · rw [abs_of_nonneg h₁, max_eq_left h₁]; ring
    _ = _ := by rw [Finset.sum_sub_distrib, zero, ← Finset.mul_sum, sub_zero]

end Shellsort.JK.Circular.Lift

