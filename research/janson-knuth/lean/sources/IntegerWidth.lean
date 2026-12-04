import SpacingArea
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Floor.Semifield

/-! Exact integer width counting for one pivot. A point in the pivot's
own slot is at distance g and stays outside every tested width. -/

noncomputable section
open scoped BigOperators
open Shellsort.JK.Spacing

namespace Shellsort.JK.IntegerWidth

/-- Number of distances no greater than the integer width. The order of the labels is arbitrary. -/
def count {m : ℕ} (d : Fin m → ℕ) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => d i ≤ w)).card

theorem count_as_steps {m : ℕ} (d : Fin m → ℕ) (w : ℕ) :
    (count d w : ℝ) = ∑ i, step (d i : ℝ) (w : ℝ) := by
  simp only [step, Nat.cast_le, Finset.sum_boole, count]

private theorem layer_of_le {a b g : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ g) :
    ∑ w ∈ Finset.Ico 1 g, |step (a : ℝ) (w : ℝ) - step (b : ℝ) (w : ℝ)| =
    |(a : ℝ) - (b : ℝ)| := by
  have bit (w : ℕ) : |step (a : ℝ) (w : ℝ) - step (b : ℝ) (w : ℝ)| =
      if a ≤ w ∧ w < b then (1:ℝ) else 0 := by
    by_cases h : a ≤ w
    · by_cases j : b ≤ w
      · simp [step, h, j, not_lt_of_ge j]
      · simp [step, h, j, lt_of_not_ge j]
    · have j : ¬ b ≤ w := by omega
      simp [step, h, j]
  have sets : (Finset.Ico 1 g).filter (fun w => a ≤ w ∧ w < b) = Finset.Ico a b := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  simp_rw [bit]
  rw [Finset.sum_boole, sets, Nat.card_Ico, Nat.cast_sub hab,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
  ring

/-- The number of tested integer widths on which two threshold indicators
differ is exactly the distance between the thresholds. -/
theorem width_layer {a b g : ℕ} (ha : a ∈ Finset.Icc 1 g) (hb : b ∈ Finset.Icc 1 g) :
    ∑ w ∈ Finset.Ico 1 g, |step (a : ℝ) (w : ℝ) - step (b : ℝ) (w : ℝ)| =
    |(a : ℝ) - (b : ℝ)| := by
  rcases Finset.mem_Icc.mp ha with ⟨ha, hag⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb, hbg⟩
  rcases le_total a b with hab | hba
  · exact layer_of_le ha hab hbg
  · simpa only [abs_sub_comm] using layer_of_le hb hba hag

/-- The discrete CDF identity includes ties and the full-circle distance g. -/
theorem discrete_sorted_cdf {g m : ℕ} {a b : Fin m → ℕ} (ha : Monotone a) (hb : Monotone b)
    (hA : ∀ i, a i ∈ Finset.Icc 1 g) (hB : ∀ i, b i ∈ Finset.Icc 1 g) :
    (∑ w ∈ Finset.Ico 1 g, |(count a w : ℝ) - (count b w : ℝ)|) =
    ∑ i, |(a i : ℝ) - (b i : ℝ)| := by
  have ha' : Monotone (fun i => (a i : ℝ)) := fun _ _ hij => Nat.cast_le.mpr (ha hij)
  have hb' : Monotone (fun i => (b i : ℝ)) := fun _ _ hij => Nat.cast_le.mpr (hb hij)
  simp_rw [count_as_steps, split_cdf_gap ha' hb']
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => width_layer (hA i) (hB i))

/-- Exact integer ceiling for the one-based kth regular threshold. -/
def target (h g : ℕ) (i : Fin (h-1)) : ℕ := (g*(i.val+1)) ⌈/⌉ h

theorem target_formula (h g : ℕ) (i : Fin (h-1)) :
    target h g i = (g*(i.val+1)+h-1)/h := Nat.ceilDiv_eq_add_pred_div _ _

theorem target_real_ceil {h g : ℕ} (hh : 0 < h) (i : Fin (h-1)) :
    target h g i = ⌈(g : ℝ) * (i.val+1) / h⌉₊ := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have spec (w : ℕ) : target h g i ≤ w ↔ ⌈(g : ℝ) * (i.val+1) / h⌉₊ ≤ w := by
    rw [target, ceilDiv_le_iff_le_mul hh, Nat.ceil_le, div_le_iff₀ hr,
      mul_comm (w : ℝ) (h : ℝ)]
    norm_cast
  exact le_antisymm ((spec _).mpr le_rfl) ((spec _).mp le_rfl)

theorem floor_baseline (h g w : ℕ) : ⌊(h : ℝ) * w / g⌋₊ = h*w/g := by
  rw [← Nat.cast_mul, Nat.floor_div_natCast, Nat.floor_natCast]

theorem target_le_width {h g : ℕ} (hh : 0 < h) (hg : 0 < g) (i : Fin (h-1)) (w : ℕ) :
    target h g i ≤ w ↔ i.val < h*w/g := by
  rw [target, ceilDiv_le_iff_le_mul hh, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hg,
    Nat.mul_comm g]

theorem target_mono {h g : ℕ} (hh : 0 < h) : Monotone (target h g) := by
  intro i j hij
  apply (gc_mul_ceilDiv hh).monotone_l
  exact Nat.mul_le_mul_left g (Nat.add_le_add_right (show i.val ≤ j.val from hij) 1)

theorem target_bounds {h g : ℕ} (hh : 0 < h) (hg : 0 < g) (i : Fin (h-1)) :
    target h g i ∈ Finset.Icc 1 g := by
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! hzero
    have hle : target h g i ≤ 0 := by omega
    have hz := (target_le_width hh hg i 0).mp hle
    simp at hz
  · rw [target, ceilDiv_le_iff_le_mul hh, Nat.mul_comm h g]
    exact Nat.mul_le_mul_left g (by omega)

theorem target_count {h g : ℕ} (hh : 0 < h) (hg : 0 < g) {w : ℕ} (hw : w < g) :
    count (target h g) w = h*w/g := by
  have hr : h*w/g < h := (Nat.div_lt_iff_lt_mul hg).mpr (Nat.mul_lt_mul_of_pos_left hw hh)
  let q := h*w/g
  have hq : q ≤ h-1 := by dsimp [q]; omega
  have each (i : Fin (h-1)) : target h g i ≤ w ↔ i.val < q := target_le_width hh hg i w
  have hsum : (∑ i : Fin (h-1), if i.val < q then (1:ℕ) else 0) = q := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < q then 1 else 0), Finset.sum_boole]
    have hf : (Finset.range (h-1)).filter (fun j => j < q) = Finset.range q := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp only [hf, Finset.card_range, Nat.cast_id]
  calc
    _ = ∑ i : Fin (h-1), if target h g i ≤ w then 1 else 0 := by simp [count]
    _ = _ := by simpa only [each] using hsum

/-- Unordered input distances, including repeated values, are sorted inside the theorem. -/
def ordered {m : ℕ} (d : Fin m → ℕ) : Fin m → ℕ := d ∘ Tuple.sort d

theorem count_ordered {m : ℕ} (d : Fin m → ℕ) (w : ℕ) : count (ordered d) w = count d w := by
  have s : (count (ordered d) w : ℝ) = (count d w : ℝ) := by
    rw [count_as_steps, count_as_steps]
    exact Equiv.sum_comp (Tuple.sort d) (fun i => step (d i : ℝ) (w : ℝ))
  exact_mod_cast s

/-- The normalised physical width score. Natural division in the baseline
is the integer floor, and the bounds of Ico are exactly 1,...,g−1. -/
def score {h : ℕ} (g : ℕ) (d : Fin (h-1) → ℕ) : ℝ :=
  (∑ w ∈ Finset.Ico 1 g, |(count d w : ℝ) - (h*w/g : ℕ)|) / g

theorem score_eq_ordered_distances {h g : ℕ} (hh : 0 < h) (hg : 0 < g)
    (d : Fin (h-1) → ℕ) (hd : ∀ i, d i ∈ Finset.Icc 1 g) :
    score g d = (∑ i, |(ordered d i : ℝ) - (target h g i : ℝ)|) / g := by
  have e := discrete_sorted_cdf (Tuple.monotone_sort d) (target_mono (g := g) hh)
    (fun i => hd (Tuple.sort d i)) (target_bounds hh hg)
  unfold score
  congr 1
  change (∑ w ∈ Finset.Ico 1 g, |(count (ordered d) w : ℝ) - (count (target h g) w : ℝ)|) =
    ∑ i, |(ordered d i : ℝ) - (target h g i : ℝ)| at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' := (Finset.mem_Ico.mp hw).2
  change |(count d w : ℝ) - (h*w/g : ℕ)| = |(count (ordered d) w : ℝ) - (count (target h g) w : ℝ)|
  rw [count_ordered, target_count hh hg hw']

end Shellsort.JK.IntegerWidth

