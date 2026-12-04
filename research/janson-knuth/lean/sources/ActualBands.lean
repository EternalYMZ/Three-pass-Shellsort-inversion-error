import AbelBands
import PhysicalSubset

/-! Integrating a lower profile against the actual twice-sorted permutation cost. -/
noncomputable section
namespace Shellsort.JK.Abel
open Set MeasureTheory Finset Shellsort.JK.Certified Shellsort.JK.Truncation
open scoped BigOperators

/-- The average at the two reflected thresholds permits lower bounds obtained
by pairing t and 1-t before estimating the reward. -/
def signedProfile (n h g : ℕ) (t : ℝ) : ℝ :=
  2 * psi h g / g - (thresholdCost n h g t + thresholdCost n h g (1-t))/2

theorem signedProfile_reflect (n h g : ℕ) (t : ℝ) :
    signedProfile n h g (1-t) = signedProfile n h g t := by
  unfold signedProfile
  rw [sub_sub_cancel]
  ring

theorem signedProfile_continuous (n h g : ℕ) : Continuous (signedProfile n h g) := by
  have hc := thresholdCost_continuous n h g
  unfold signedProfile
  fun_prop

/-- Exact physical normalization for the signed, reflected profile. -/
theorem signedProfile_integral {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) :
    (∫ t in (0:ℝ)..1, signedProfile n h g t) =
      2*(n*psi h g-actualCost n h g)/((n:ℝ)*g) := by
  let f := thresholdCost n h g
  have cf : Continuous f := thresholdCost_continuous n h g
  have cr : Continuous (fun t => f (1-t)) := cf.comp (continuous_const.sub continuous_id)
  have reflected := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  simp only [sub_self, sub_zero] at reflected
  have actual := (normalized_actual_integral n h g hh hg hc).symm
  change (∫ t in (0:ℝ)..1, 2*psi h g/g-(f t+f (1-t))/2) = _
  have ci : Continuous (fun t => (f t+f (1-t))/2) :=
    Continuous.div_const (Continuous.add (f:=f) (g:=fun t => f (1-t)) cf cr) _
  rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => 2*psi h g/g)
        (g:=fun t => (f t+f (1-t))/2) intervalIntegrable_const (ci.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cr.intervalIntegrable _ _), reflected]
  change (1-0:ℝ) • (2*psi h g/g) - ((∫ t in (0:ℝ)..1, thresholdCost n h g t) +
     (∫ t in (0:ℝ)..1, thresholdCost n h g t))/2 = _
  rw [actual]
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have gr : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [sub_zero, one_smul]
  field_simp
  ring

theorem stepProfile_reflect (tail : ℝ) {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ)
    (a t : ℝ) : stepProfile tail S cut jump a (1-t) = stepProfile tail S cut jump a t := by
  unfold stepProfile
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have eq : (1-t ∈ lowSet a (cut j)) ↔ (t ∈ lowSet a (cut j)) := by
    change clock a (1-t) ≤ cut j ↔ _
    rw [clock_reflect]
    rfl
  by_cases ht : t ∈ lowSet a (cut j)
  · simp [ht, eq.mpr ht]
  · have outer : 1-t ∉ lowSet a (cut j) := fun e => ht (eq.mp e)
    simp [ht, outer]

/-- The sign criterion needs the physical envelope only on the left half, and
the endpoint score is for a full continuum of length ratios. -/
theorem actual_sign_of_band {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) {ι : Type*} (S : Finset ι) (cut jump : ι → ℝ) {tail l a r : ℝ}
    (hl : l ≤ a) (hr : a ≤ r)
    (physical : ∀ t ∈ Icc (0:ℝ) (1/2), stepProfile tail S cut jump a t ≤ signedProfile n h g t)
    (score : 0 ≤ tail + ∑ j ∈ S, if 0 ≤ jump j then jump j * lowMass r (cut j)
                                 else jump j * lowMass l (cut j)) :
    actualCost n h g ≤ n*psi h g := by
  have allp : ∀ t ∈ Icc (0:ℝ) 1, stepProfile tail S cut jump a t ≤ signedProfile n h g t := by
    intro t ht
    by_cases small : t ≤ 1/2
    · exact physical t ⟨ht.1,small⟩
    have inside : 1-t ∈ Icc (0:ℝ) (1/2) := ⟨sub_nonneg.mpr ht.2, by linarith⟩
    simpa only [stepProfile_reflect, signedProfile_reflect] using physical (1-t) inside
  have good := score.trans (band_lower S cut jump hl hr _ ((signedProfile_continuous n h g).intervalIntegrable _ _) allp)
  rw [signedProfile_integral hn hh hg hc] at good
  have pos : (0:ℝ) < (n:ℝ)*g := by positivity
  have num := (le_div_iff₀ pos).mp good
  linarith

end Shellsort.JK.Abel
end
