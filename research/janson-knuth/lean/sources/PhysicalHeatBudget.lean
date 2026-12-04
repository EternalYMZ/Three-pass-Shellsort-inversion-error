import PhysicalHeatRecurrence

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod
open scoped BigOperators
variable {g : ℕ} [NeZero g]

@[simp] theorem heatWeight_zero (h : ℕ) : heatWeight h (0:ZMod g)=1 := by
  simp [heatWeight,attenuation]

theorem heatWeight_nonneg (h : ℕ) (u : ZMod g) : 0≤heatWeight h u :=
  (Real.exp_pos _).le

theorem heatWeight_le_one (h : ℕ) (u : ZMod g) : heatWeight h u≤1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (attenuation_nonneg _)

@[simp] theorem coordinateWeight_zero (h ell : ℕ) : coordinateWeight h ell (0:ZMod g)=1 := by
  simp [coordinateWeight]

theorem coordinateWeight_nonneg (h ell : ℕ) (u : ZMod g) : 0≤coordinateWeight h ell u := by
  unfold coordinateWeight
  apply mul_nonneg _ (heatWeight_nonneg ..)
  split <;> positivity

/-- The exceptional owner weight after exactly one nonzero coordinate is c.
Subsequent nonzero coordinates may cancel one another. -/
def budgetRec (width : ℕ → ℝ) (H c : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d=0 then 0 else (if d=1 then c else 1) * width d
  | m+1, d => budgetRec width H c m d + H * budgetRec width H c m (d+1)

theorem budgetRec_nonneg {width : ℕ → ℝ} {H c : ℝ} (w0 : ∀ d,0≤width d)
    (H0 : 0≤H) (c0 : 0≤c) (m d : ℕ) : 0≤budgetRec width H c m d := by
  induction m generalizing d with
  | zero =>
    simp only [budgetRec]
    split
    · exact le_rfl
    · exact mul_nonneg (by split <;> positivity) (w0 d)
  | succ m ih => exact add_nonneg (ih d) (mul_nonneg H0 (ih _))

/-- The cyclic recurrence admits a scalar majorant whose size is independent of
the number of residues. Its two inputs are the nonzero mass and the largest
nontrivial owner weight. -/
theorem widthRec_le_budget (N ell : ℕ) (H c : ℝ) (H0 : 0≤H) (c0 : 0≤c)
    (mass : ∑ u ∈ (univ.erase (0:ZMod g)), coordinateWeight (N+1) ell u ≤ H)
    (peak : ∀ v : ZMod g, v≠0 → heatWeight (N+1) v≤c)
    (m d : ℕ) (s : ZMod g) (empty_sum : d=0 → s=0) (single_sum : d=1 → s≠0) :
    widthRec N g ell m d s ≤ budgetRec (widthTerm N g ell) H c m d := by
  have w0 (j : ℕ) : 0≤widthTerm N g ell j := abs_nonneg _
  induction m generalizing d s with
  | zero =>
    simp only [widthRec,terminalWeight,budgetRec]
    by_cases h0 : d=0
    · simp [h0]
    · simp only [h0,ite_false]
      by_cases h1 : d=1
      · simp only [h1,ite_true]
        exact mul_le_mul_of_nonneg_right (peak _ (neg_ne_zero.mpr (single_sum h1))) (w0 1)
      · simp only [h1,ite_false]
        exact mul_le_mul_of_nonneg_right (heatWeight_le_one ..) (w0 _)
  | succ m ih =>
    simp only [widthRec,budgetRec]
    rw [← sum_erase_add _ _ (mem_univ (0:ZMod g)),add_comm]
    simp only [coordinateWeight_zero,ite_true,add_zero,one_mul]
    apply add_le_add (ih d s empty_sum single_sum)
    trans ∑ u ∈ univ.erase (0:ZMod g), coordinateWeight (N+1) ell u *
      budgetRec (widthTerm N g ell) H c m (d+1)
    · apply sum_le_sum
      intro u hu
      have un := (mem_erase.mp hu).1
      simp only [un,ite_false]
      apply mul_le_mul_of_nonneg_left _ (coordinateWeight_nonneg ..)
      apply ih
      · omega
      · intro he
        have e : d=0 := by omega
        simpa [empty_sum e] using un
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right mass (budgetRec_nonneg w0 H0 c0 ..)

end Shellsort.JK.Spectrum
end