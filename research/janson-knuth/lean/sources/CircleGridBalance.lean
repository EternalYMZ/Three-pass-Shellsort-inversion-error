import JKSign.Smoothing
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Exact mean and convex cost of a circular lattice with identically
distributed perturbations. The counting arc is open at its start and closed
at its end, including for atoms on either endpoint. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Shellsort.JK.CircleGrid

/-- Residues of the next k integers after the integer b, on a circle of h slots. -/
def nextResidues (h k : ℕ) [NeZero h] (b : ℤ) : Finset (ZMod h) :=
  (Finset.range k).image (fun j : ℕ => ((b : ZMod h) + 1) + (j : ZMod h))

/-- No two of at most h successive residues agree. -/
theorem card_nextResidues {h k : ℕ} [NeZero h] (hk : k ≤ h) (b : ℤ) :
    (nextResidues h k b).card = k := by
  unfold nextResidues
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj eq
  have castEq : (i : ZMod h) = j := add_left_cancel eq
  have ei := congrArg ZMod.val castEq
  have il : i < h := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have jl : j < h := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  simpa only [ZMod.val_natCast_of_lt il, ZMod.val_natCast_of_lt jl] using ei

/-- The arithmetic enumeration agrees exactly with the real half-open arc
on the unfolded line in units of one grid cell. -/
theorem mem_nextResidues_floor_iff {h k : ℕ} [NeZero h] (x : ℝ) (s : ZMod h) :
    s ∈ nextResidues h k ⌊x⌋ ↔
      ∃ z : ℤ, (z : ZMod h) = s ∧ x < (z : ℝ) ∧ (z : ℝ) ≤ x + k := by
  constructor
  · rintro hmem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
    have hj' : j < k := Finset.mem_range.mp hj
    refine ⟨⌊x⌋ + 1 + (j : ℤ), by push_cast; rfl, ?_, ?_⟩
    · rw [← Int.floor_lt]
      omega
    · rw [← Int.le_floor, Int.floor_add_natCast]
      omega
  · rintro ⟨z, rfl, hl, hr⟩
    have hl' : ⌊x⌋ < z := Int.floor_lt.mpr hl
    have hr' := Int.le_floor.mpr hr
    rw [Int.floor_add_natCast] at hr'
    let j := (z - ⌊x⌋ - 1).toNat
    have he : ⌊x⌋ + 1 + (j : ℤ) = z := by dsimp [j]; omega
    have hj : j < k := by omega
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    have eq := congrArg (fun a : ℤ => (a : ZMod h)) he
    simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using eq

/-- The label s represents s/h mod 1. Its common displacement is d.
Passing to an arbitrary integer lift removes any condition on x or d. -/
theorem mem_shifted_grid_iff {h k : ℕ} [NeZero h] (x d : ℝ) (s : ZMod h) :
    s ∈ nextResidues h k ⌊(h : ℝ) * (x - d)⌋ ↔
      ∃ z : ℤ, (z : ZMod h) = s ∧
        x < d + (z : ℝ) / h ∧ d + (z : ℝ) / h ≤ x + (k : ℝ) / h := by
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (NeZero.pos h)
  rw [mem_nextResidues_floor_iff]
  constructor
  · rintro ⟨z, hz, hl, hr⟩
    refine ⟨z, hz, ?_, ?_⟩
    · apply (sub_lt_iff_lt_add'.mp ?_)
      apply (lt_div_iff₀ hh).mpr
      simpa [mul_comm] using hl
    · apply (le_sub_iff_add_le'.mp ?_)
      apply (div_le_iff₀ hh).mpr
      calc
        (z : ℝ) ≤ (h : ℝ) * (x - d) + k := hr
        _ = (x + (k : ℝ) / h - d) * h := by field_simp; ring
  · rintro ⟨z, hz, hl, hr⟩
    refine ⟨z, hz, ?_, ?_⟩
    · have hi := (lt_div_iff₀ hh).mp (sub_lt_iff_lt_add'.mpr hl)
      simpa [mul_comm] using hi
    · have hi := (div_le_iff₀ hh).mp (le_sub_iff_add_le'.mpr hr)
      calc
        (z : ℝ) ≤ (x + (k : ℝ) / h - d) * h := hi
        _ = (h : ℝ) * (x - d) + k := by field_simp; ring

/-- Indicator of the half-open arc (x,x+k/h] on the unit circle. -/
def hit {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (s : ZMod h) (d : ℝ) : ℝ :=
  if s ∈ nextResidues h k ⌊(h : ℝ) * (x - d)⌋ then 1 else 0

/-- Each common displacement puts exactly k grid points in the arc. -/
theorem sum_hit {h k : ℕ} [NeZero h] (hk : k ≤ h) (x d : ℝ) :
    ∑ s : ZMod h, hit k x s d = (k : ℝ) := by
  classical
  simp [hit, card_nextResidues hk]

private theorem measurable_hit {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (s : ZMod h) :
    Measurable (hit k x s) := by
  let f (b : ℤ) : ℝ := if s ∈ nextResidues h k b then 1 else 0
  have hm : Measurable (fun d : ℝ => ⌊(h : ℝ) * (x - d)⌋) :=
    (measurable_const.mul (measurable_const.sub measurable_id)).floor
  exact (measurable_of_countable f).comp hm

private theorem hit_mem_Icc {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (s : ZMod h) (d : ℝ) :
    hit k x s d ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> simp

private theorem integrable_hit {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (s : ZMod h)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable (hit k x s) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_hit k x s).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun d => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hit_mem_Icc k x s d).1]
    exact (hit_mem_Icc k x s d).2)

/-- Marginal probability for a displacement sampled from any common law. -/
def hitProbability {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (μ : Measure ℝ)
    (s : ZMod h) : ℝ := ∫ d, hit k x s d ∂μ

theorem hitProbability_mem_Icc {h : ℕ} [NeZero h] (k : ℕ) (x : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : ZMod h) : hitProbability k x μ s ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg (fun d => (hit_mem_Icc k x s d).1)
  · change (∫ d, hit k x s d ∂μ) ≤ 1
    calc
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono (integrable_hit k x s μ)
        (integrable_const _) (fun d => (hit_mem_Icc k x s d).2)
      _ = 1 := by simp

/-- The mean of the count is k even when the common perturbation law
has atoms. Independence is required only for the subsequent product law. -/
theorem sum_hitProbability {h k : ℕ} [NeZero h] (hk : k ≤ h) (x : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∑ s : ZMod h, hitProbability k x μ s = (k : ℝ) := by
  unfold hitProbability
  rw [← integral_finsetSum _ (fun s _ => integrable_hit k x s μ)]
  simp [sum_hit hk]

/-- For independent perturbations of the h points, the hit-count product law
is below the Bin(h,k/h) law for every discrete-convex payoff. -/
theorem hitCount_convexOrder {h k : ℕ} [NeZero h] (hk : k ≤ h) (x : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℕ → ℝ)
    (hf : ∀ m, 0 ≤ f m - 2 * f (m + 1) + f (m + 2)) :
    mean (productWeight (fun i : Fin h => bernoulliWeight
      (hitProbability k x μ (ZMod.finEquiv h i)))) (fun z => f (bitCount z)) ≤
      mean (bernoulliVectorWeight ((k : ℝ) / h) h) (fun z => f (bitCount z)) := by
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (NeZero.pos h)
  apply bernoulli_convex_order
  · intro i
    exact hitProbability_mem_Icc k x μ _
  · exact ⟨by positivity, (div_le_one hh).mpr (by exact_mod_cast hk)⟩
  · calc
      _ = ∑ s : ZMod h, hitProbability k x μ s :=
        (ZMod.finEquiv h).toEquiv.sum_comp (hitProbability k x μ)
      _ = k := sum_hitProbability hk x μ
      _ = (h : ℝ) * ((k : ℝ) / h) := by field_simp
  · exact hf

/-- Stop loss at the arithmetic center, as used by the spacing identity. -/
theorem hitCount_stopLoss {h k : ℕ} [NeZero h] (hk : k ≤ h) (x : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mean (productWeight (fun i : Fin h => bernoulliWeight
      (hitProbability k x μ (ZMod.finEquiv h i))))
        (fun z => max ((k : ℝ) - (bitCount z : ℝ)) 0) ≤
    mean (bernoulliVectorWeight ((k : ℝ) / h) h)
        (fun z => max ((k : ℝ) - (bitCount z : ℝ)) 0) := by
  apply hitCount_convexOrder (f := fun m => max ((k : ℝ) - (m : ℝ)) 0) hk x μ
  intro m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rcases le_total (m + 2) k with ha | hb
  · have ha' : (m : ℝ) + 2 ≤ k := by exact_mod_cast ha
    simp [max_eq_left (show 0 ≤ (k : ℝ)-m by linarith),
      max_eq_left (show 0 ≤ (k : ℝ)-(m+1) by linarith),
      max_eq_left (show 0 ≤ (k : ℝ)-(m+2) by linarith)]
    linarith
  · rcases le_total k m with ha | hc
    · have ha' : (k : ℝ) ≤ m := by exact_mod_cast ha
      simp [max_eq_right (show (k : ℝ)-m ≤ 0 by linarith),
        max_eq_right (show (k : ℝ)-(m+1) ≤ 0 by linarith),
        max_eq_right (show (k : ℝ)-(m+2) ≤ 0 by linarith)]
    · have hb' : (k : ℝ) ≤ (m : ℝ)+2 := by exact_mod_cast hb
      have hc' : (m : ℝ) ≤ k := by exact_mod_cast hc
      rw [max_eq_left (show 0 ≤ (k : ℝ)-m by linarith),
        max_eq_right (show (k : ℝ)-(m+2) ≤ 0 by linarith)]
      rcases le_total ((k : ℝ) - (m+1)) 0 with hv | hv
      · rw [max_eq_right hv]; linarith
      · rw [max_eq_left hv]; linarith

end Shellsort.JK.CircleGrid
