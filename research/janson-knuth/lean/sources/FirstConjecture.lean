import PhysicalHitModes
import FoldModes
import ArcModeIntegral
import AllGapAssembly

/-! Unconditional binomial-reference error on the executed (h,g,1) passes. -/
noncomputable section
namespace Shellsort.JK.FirstError
open Finset Real Set Spectrum
open scoped BigOperators

theorem observed_arc_error {n N g : ℕ} (hg : 0<g) (hc : (N+1).Coprime g)
    (i : Fin n) (ell : ℕ) (hl : ell<g) :
    |observedArc (N+1) g ell i-referenceArc (N+1) g ell| ≤
      sqrt 3*sqrt N*arcScale n (N+1) g := by
  let _ : NeZero g := ⟨hg.ne'⟩
  let f := deviation N g ell i
  have cf := continuous_deviation N g ell i
  have cap := fun t ht => deviation_unit g ell i t ht hg hc hl
  rw [← integral_deviation]
  by_cases zero : n/(N+1)=0
  · rw [arcScale_zero zero hg,mul_one]
    have w := intervalIntegral.norm_integral_le_integral_norm (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ)≤1) (f:=f)
    have u := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ)≤1)
      (cf.abs.intervalIntegrable _ _) intervalIntegrable_const cap
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const,sub_zero,one_smul] using w.trans u
  let m := n/(N+1)
  have hm : 1≤m := Nat.one_le_iff_ne_zero.mpr zero
  have hp : 0<(m:ℝ) := by exact_mod_cast hm
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |f t| ≤ sqrt 3*sqrt N*∑ j ∈ Finset.Ico 1 g, exp (-4*(m:ℝ)*(j:ℝ)^2/(g:ℝ)^2*t*(1-t)) := by
    let d := (∑ k ∈ (univ : Finset (ZMod g)).erase 0, exp (-(m:ℝ)*t*(1-t)*attenuation k))/2
    have localBound := deviation_bound g ell i t d ht hg hc hl
      (fun y s => physical_hit_modes g ell i y s t ht hc hl.le)
    rw [Real.sqrt_mul (by positivity : 0≤3*(N:ℝ)),Real.sqrt_mul (by norm_num : (0:ℝ)≤3)] at localBound
    exact localBound.trans (mul_le_mul_of_nonneg_left (sqrt_mode_sum_le (g:=g) m ht) (by positivity))
  have integrated := ArcIntegral.integral_of_mode_cap hp gp (by positivity : 0≤sqrt 3*sqrt N)
    (Finset.Ico 1 g) (by simp) f cf cap bound
  simpa only [arcScale, max_eq_right hm, m] using integrated

/-- Both estimates hold for the actual permutation cost, with no sign, mixing,
per-arc, certificate or size hypotheses. In the finite estimate the denominator
uses one when n<h, precisely where the unit cap applies. -/
theorem first_conjecture {n h g : ℕ} (hh : 0<h) (hg : 0<g) (hc : h.Coprime g) :
    let err := |uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ))-n*psi h g|
    err ≤ n*((g-1:ℕ):ℝ)*(sqrt 3*sqrt ((h-1:ℕ):ℝ)*arcScale n h g)/2 ∧
    err ≤ Real.pi^2/(2*sqrt 3)*(g:ℝ)^3*h*sqrt h := by
  apply all_gap_assembly hh hg hc
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  intro i ell _ hl
  simpa only [Nat.succ_sub_one] using observed_arc_error hg hc i ell hl

end Shellsort.JK.FirstError
end
