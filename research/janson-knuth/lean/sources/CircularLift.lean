import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Unanchoring point counts on the circle. The first block of the lift lies in the fixed unit interval. Equal consecutive
positions are allowed. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.Circular

/-- One period is represented by its sorted lift to the nonnegative line.
With h points per turn, lifting the index by h adds one to the coordinate. -/
structure Lift (h : ℕ) where
  pos : ℕ → ℝ
  monotone : Monotone pos
  base : ∀ i, i < h → pos i ∈ Set.Ico (0 : ℝ) 1
  period : ∀ i, pos (i + h) = pos i + 1

namespace Lift

variable {h : ℕ} (P : Lift h)

include P in
theorem period_pos : 0 < h := by
  by_contra! hn
  have hp := P.period 0
  rw [show 0+h = 0 by omega] at hp
  linarith

theorem pos_mul (q : ℕ) : P.pos (q * h) = P.pos 0 + (q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, P.period, ih, Nat.cast_succ]; ring

private theorem exists_above (a : ℝ) : ∃ j, a < P.pos j := by
  obtain ⟨q : ℕ, hq⟩ := exists_nat_gt (a - P.pos 0)
  refine ⟨q * h, ?_⟩
  rw [P.pos_mul]
  linarith

/-- Number of points at or below a threshold, including ties. -/
def cut (a : ℝ) : ℕ := Nat.find (P.exists_above a)

theorem lt_pos_cut (a : ℝ) : a < P.pos (P.cut a) := Nat.find_spec (P.exists_above a)

theorem pos_le_iff (i : ℕ) (a : ℝ) : P.pos i ≤ a ↔ i < P.cut a := by
  constructor
  · intro hi
    by_contra! hn
    exact (not_lt_of_ge hi) ((P.lt_pos_cut a).trans_le (P.monotone hn))
  · intro hi
    exact le_of_not_gt (Nat.find_min (P.exists_above a) hi)

theorem lt_pos_iff (i : ℕ) (a : ℝ) : a < P.pos i ↔ P.cut a ≤ i := by
  simpa only [not_le, not_lt] using not_congr (P.pos_le_iff i a)

theorem cut_mono : Monotone P.cut := by
  intro a b hab
  by_contra! hr
  exact (not_lt_of_ge ((P.pos_le_iff (P.cut b) a).mpr hr |>.trans hab)) (P.lt_pos_cut b)

theorem cut_add_one {a : ℝ} (ha : 0 ≤ a) : P.cut (a+1) = P.cut a + h := by
  apply le_antisymm
  · apply (P.lt_pos_iff _ _).mp
    rw [P.period]
    linarith [P.lt_pos_cut a]
  · have hh := P.period_pos
    have hl := (P.base (h-1) (by omega)).2
    have hlast := (P.pos_le_iff (h-1) (a+1)).mp (by linarith)
    have hbound : h ≤ P.cut (a+1) := by omega
    have he : P.cut (a+1) - h + h = P.cut (a+1) := by omega
    have hgt := P.lt_pos_cut (a+1)
    rw [← he, P.period] at hgt
    have hp : P.cut a ≤ P.cut (a+1)-h :=
      (P.lt_pos_iff _ _).mp (by linarith)
    omega

/-- The number of lifted points in (x,x+v]. -/
def arcCount (x v : ℝ) : ℕ := P.cut (x+v) - P.cut x

theorem arcCount_eq_card (x v : ℝ) :
    P.arcCount x v = ((Finset.range (P.cut (x+v))).filter
      (fun i => x < P.pos i ∧ P.pos i ≤ x+v)).card := by
  have he : (Finset.range (P.cut (x+v))).filter (fun i => x < P.pos i ∧ P.pos i ≤ x+v) =
      Finset.Ico (P.cut x) (P.cut (x+v)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      P.lt_pos_iff, P.pos_le_iff]
    tauto
  rw [he, Nat.card_Ico]
  rfl

/-- Indicator of the half-open witness segment [a,b). -/
def segment (a b t : ℝ) : ℝ := if a ≤ t ∧ t < b then 1 else 0

/-- Over exactly two candidate copies of the pivot index, the segment witnesses
for a fixed arc start count the point deficit of the arc. -/
theorem witness_count {k : ℕ} (hk : k ≤ h) {x v : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hv : 0 ≤ v) :
    (∑ i ∈ Finset.range (2*h), segment (P.pos i) (P.pos (i+k) - v) (x+1)) =
      ((k - P.arcCount x v : ℕ) : ℝ) := by
  let L := P.cut (x+1)
  let R := P.cut (x+1+v)
  have hLR : L ≤ R := P.cut_mono (by linarith)
  have hR : h ≤ R := by
    dsimp [R]
    rw [show x + 1 + v = (x+v)+1 by ring, P.cut_add_one (by linarith [hx.1])]
    omega
  have hL : L ≤ 2*h := by
    apply (P.lt_pos_iff _ _).mp
    rw [P.pos_mul]
    norm_num
    linarith [hx.2, (P.base 0 P.period_pos).1]
  have hd : R - L = P.arcCount x v := by
    dsimp [L,R,arcCount]
    rw [show x + 1 + v = (x+v)+1 by ring, P.cut_add_one hx.1, P.cut_add_one (by linarith [hx.1])]
    omega
  have he : (Finset.range (2*h)).filter
      (fun i => P.pos i ≤ x+1 ∧ x+1 < P.pos (i+k)-v) = Finset.Ico (R-k) L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      P.pos_le_iff, lt_sub_iff_add_lt, P.lt_pos_iff]
    change (i < 2*h ∧ i < L ∧ R ≤ i+k) ↔ R-k ≤ i ∧ i < L
    omega
  simp only [segment, Finset.sum_boole, he, Nat.card_Ico]
  exact_mod_cast (show L - (R-k) = k - P.arcCount x v by omega)

/-- All h cyclic k-successor distances have total k. -/
theorem sum_k_distances (k : ℕ) :
    (∑ i ∈ Finset.range h, (P.pos (i+k) - P.pos i)) = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (∑ i ∈ Finset.range h, (P.pos (i+k+1) - P.pos (i+k))) = 1 := by
      calc
        _ = ∑ i ∈ Finset.range h, (P.pos (k+(i+1)) - P.pos (k+i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show i+k+1 = k+(i+1) by omega, Nat.add_comm i k]
        _ = P.pos (k+h) - P.pos (k+0) := Finset.sum_range_sub (fun i => P.pos (k+i)) h
        _ = 1 := by rw [P.period, Nat.add_zero]; ring
    calc
      _ = ∑ i ∈ Finset.range h, ((P.pos (i+k+1) - P.pos (i+k)) +
          (P.pos (i+k) - P.pos i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Nat.add_succ]
            ring
      _ = _ := by rw [Finset.sum_add_distrib, hs, ih, Nat.cast_succ]; ring

end Lift

end Shellsort.JK.Circular

