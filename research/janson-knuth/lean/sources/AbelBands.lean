import TruncatedClock

/-! Signed staircase integration on a continuous band of chain lengths. -/
noncomputable section
namespace Shellsort.JK.Abel
open Set MeasureTheory Finset
open Shellsort.JK.Truncation
open scoped BigOperators

/-- Twice the left-hand length is the full mass, including a cutoff above the peak. -/
theorem lowMass_exact {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    lowMass a v = if a ≤ 4*v then 1 else 1 - Real.sqrt (1-4*v/a) := by
  split_ifs with full
  · exact (lowMean_full ha hv full).1
  obtain ⟨z,hz,hhalf,(⟨bad,_⟩ | ⟨ha',_,cut⟩),mass,_⟩ := low_mass_and_mean ha hv
  · exact (full bad).elim
  have ap : a ≠ 0 := ne_of_gt (by linarith)
  have zpos : 0 ≤ 1-2*z := by linarith
  have sq : 1-4*v/a = (1-2*z)^2 := by
    rw [← cut]
    unfold clock
    field_simp
    ring
  rw [sq, Real.sqrt_sq zpos, mass]
  ring

private theorem indIntegrable (a v : ℝ) :
    IntervalIntegrable ((lowSet a v).indicator (fun _ => (1:ℝ))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have cont : Continuous (clock a) := by unfold clock; fun_prop
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
    (continuous_const.intervalIntegrable (μ:=volume) 0 1)).indicator
    (measurableSet_le cont.measurable measurable_const)

/-- Enlarging the chain-length ratio can only shrink a clock sublevel set. -/
theorem lowMass_antitone (v : ℝ) : Antitone (fun a => lowMass a v) := by
  intro a b hab
  apply intervalIntegral.integral_mono_on zero_le_one (indIntegrable b v) (indIntegrable a v)
  intro t ht
  have ab : clock a t ≤ clock b t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab ht.1) (sub_nonneg.mpr ht.2)
  by_cases bt : t ∈ lowSet b v
  · have at' : t ∈ lowSet a v := le_trans ab bt
    simp [bt, at']
  · rw [Set.indicator_of_notMem bt]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- Abel summation written as a sum of sublevel indicators. Each 'jump' is the
height on the left minus the height on the right. It can have either sign. -/
def stepProfile (tail : ℝ) {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ)
    (a t : ℝ) : ℝ :=
  tail + ∑ j ∈ S, jump j * (lowSet a (cut j)).indicator (fun _ => (1:ℝ)) t

private theorem pointwiseIntegrable {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ j ∈ S, IntervalIntegrable (f j) volume 0 1) :
    IntervalIntegrable (fun t => ∑ j ∈ S, f j t) volume 0 1 := by
  have eq : (fun t => ∑ j ∈ S, f j t) = ∑ j ∈ S, f j := by
    funext t
    simp only [Finset.sum_apply]
  rw [eq]
  exact IntervalIntegrable.sum S h

private theorem stepIntegrable (tail : ℝ) {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ)
    (a : ℝ) : IntervalIntegrable (stepProfile tail S cut jump a) volume 0 1 := by
  apply (continuous_const.intervalIntegrable _ _).add
  exact pointwiseIntegrable S _ fun j _ => (indIntegrable a (cut j)).const_mul (jump j)

theorem integral_stepProfile (tail : ℝ) {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ)
    (a : ℝ) : (∫ t in (0:ℝ)..1, stepProfile tail S cut jump a t) =
      tail + ∑ j ∈ S, jump j * lowMass a (cut j) := by
  have h (j) : IntervalIntegrable (fun t => jump j *
      (lowSet a (cut j)).indicator (fun _ => (1:ℝ)) t) volume 0 1 :=
    (indIntegrable a (cut j)).const_mul _
  let term (j : ι) (t : ℝ) := jump j * (lowSet a (cut j)).indicator (fun _ => (1:ℝ)) t
  have hs : IntervalIntegrable (fun t => ∑ j ∈ S, term j t) volume 0 1 := by
    exact pointwiseIntegrable S term fun j _ => h j
  change (∫ t in (0:ℝ)..1, tail + ∑ j ∈ S, term j t) = _
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c:=tail)) hs,
      intervalIntegral.integral_finsetSum (s:=S) (f:=term) (fun j _ => h j)]
  dsimp [term]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    intervalIntegral.integral_const_mul, lowMass, lowIntegral]

/-- A staircase written in heights evaluates at its correct cell even at a shared endpoint. -/
theorem jump_telescopes (h : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    h N + (∑ j ∈ range N, if k ≤ j then h j - h (j+1) else 0) = h k := by
  induction N with
  | zero =>
    have : k=0 := by omega
    simp [this]
  | succ N ih =>
    by_cases hk' : k ≤ N
    · have old := ih hk'
      rw [sum_range_succ, ite_eq_left hk']
      linarith
    · have e : k = N+1 := by omega
      have vanish : ∀ j ∈ range (N+1), ¬ k ≤ j := fun j hj => by
        have := mem_range.mp hj
        omega
      have z : (∑ j ∈ range (N+1), if k ≤ j then h j-h (j+1) else 0) = 0 :=
        sum_eq_zero fun j hj => by simp [vanish j hj]
      rw [z,add_zero,e]

/-- One certificate applies to every real a between its endpoints. -/
theorem band_lower {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ) {tail l a r : ℝ}
    (hl : l ≤ a) (hr : a ≤ r) (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1)
    (profile : ∀ t ∈ Icc (0:ℝ) 1, stepProfile tail S cut jump a t ≤ F t) :
    tail + (∑ j ∈ S, if 0 ≤ jump j then jump j * lowMass r (cut j)
                       else jump j * lowMass l (cut j)) ≤ ∫ t in (0:ℝ)..1, F t := by
  calc
    _ ≤ tail + ∑ j ∈ S, jump j * lowMass a (cut j) := by
      apply add_le_add_right
      apply sum_le_sum
      intro j _
      split_ifs with hj
      · exact mul_le_mul_of_nonneg_left (lowMass_antitone _ hr) hj
      · exact mul_le_mul_of_nonpos_left (lowMass_antitone _ hl) (le_of_not_ge hj)
    _ = ∫ t in (0:ℝ)..1, stepProfile tail S cut jump a t :=
      (integral_stepProfile tail S cut jump a).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (stepIntegrable _ _ _ _ _) hF profile

end Shellsort.JK.Abel
end
