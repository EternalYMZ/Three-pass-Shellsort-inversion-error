import PhysicalHeatRows
import PhysicalRankArea

namespace Shellsort.JK.Spectrum
open Shellsort.JK.Tail Shellsort.JK.Tail.Tables Shellsort.JK.Abel

theorem table_gap_bounds : assignments.all (fun e =>
    decide (e.1.1.Coprime e.1.2 ∧ 25≤e.1.2 ∧ e.1.2≤131)) = true := by decide +kernel

/-- For each listed gap pair this is an unconditional bound on the actual
upper-clock area for every long input. -/
theorem table_high_area {n N g : ℕ} [NeZero g] (p : Profile)
    (row : ((N+1,g),p)∈assignments) (hn : 0<n)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) :
    (1500*2048:ℝ)*scale*|a*(∫ t in knot a 512..(1/2:ℝ), signedProfile n (N+1) g t)| <
      (787154/1000000)*(listPrice p.heights:ℝ) := by
  have good : (N+1).Coprime g ∧ 25≤g ∧ g≤131 :=
    of_decide_eq_true (List.all_eq_true.mp table_gap_bounds ((N+1,g),p) row)
  have price := (table_budget_margin row).2
  rw [Nat.add_one_sub_one] at price
  have realPrice := (Rat.cast_lt (K:=ℝ)).mpr price
  push_cast at realPrice
  have bound := mul_le_mul half_exp_small (uniform_le_qUniform good.2.1 good.2.2 good.1)
      (uniformConstant_nonneg N g) (by norm_num : (0:ℝ)≤33/20)
  have actual := actual_high_area hn good.1 good.2.1 a ha large
  apply lt_of_le_of_lt _ realPrice
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc (9/250:ℝ)]
  exact actual.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

/-- For the actual endgame rows, all high-clock inputs follow from the physical
law and the rational table. The outstanding input is the lower profile on
the first 512 cells. -/
theorem table_actual_strict {n N g : ℕ} [NeZero g] (p : Profile)
    (row : ((N+1,g),p)∈assignments) (hn : 0<n)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a)
    (cells : ∀ (j : ℕ) (hj : j<p.heights.length), ∀ t ∈ Set.Icc (knot a j) (knot a (j+1)),
      (p.heights[j]:ℝ) ≤ (scale:ℝ)*signedProfile n (N+1) g t) :
    Certified.actualCost n (N+1) g < (n:ℝ)*psi (N+1) g := by
  have good : (N+1).Coprime g ∧ 25≤g ∧ g≤131 :=
    of_decide_eq_true (List.all_eq_true.mp table_gap_bounds _ row)
  have len := (Profile.of_pass (List.all_eq_true.mp all_assigned_pass _ row)).1
  have price := of_decide_eq_true (table_heat_pass row)
  exact actual_strict_from_rational_budget hn good.1 good.2.1 good.2.2 a ha large p.heights len scale
    (by decide) cells (by simpa using price)

/-- The low-clock input may instead be one lower bound on the exact finite
rank integral, allowing cancellations between any two low cells. -/
theorem table_actual_strict_from_rank_area {n N g : ℕ} [NeZero g] (p : Profile)
    (row : ((N+1,g),p)∈assignments) (hn : 0<n)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a)
    (area : (787154/1000000)*(listPrice p.heights:ℝ) ≤ (1500*2048:ℝ)*scale*(a*rankArea n (N+1) g (knot a 512))) :
    Certified.actualCost n (N+1) g < (n:ℝ)*psi (N+1) g := by
  have good : (N+1).Coprime g ∧ 25≤g ∧ g≤131 :=
    of_decide_eq_true (List.all_eq_true.mp table_gap_bounds _ row)
  have price := (table_budget_margin row).2
  rw [Nat.add_one_sub_one] at price
  have realPrice := (Rat.cast_lt (K:=ℝ)).mpr price
  push_cast at realPrice
  have bound := mul_le_mul half_exp_small (uniform_le_qUniform good.2.1 good.2.2 good.1)
      (uniformConstant_nonneg N g) (by norm_num : (0:ℝ)≤33/20)
  apply actual_strict_from_rankArea hn good.1 good.2.1 a ha large
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤9/250))
  apply lt_of_mul_lt_mul_left (a:=(1500*2048:ℝ)*scale) _ (by norm_num [scale])
  simpa only [mul_assoc] using realPrice.trans_le area

end Shellsort.JK.Spectrum