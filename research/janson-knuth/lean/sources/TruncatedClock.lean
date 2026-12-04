import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Truncated clock means and the integration of low- and high-clock bounds. -/
noncomputable section
namespace Shellsort.JK.Truncation
open Set MeasureTheory

def clock (a t : ℝ) : ℝ := a*t*(1-t)

def lowSet (a v : ℝ) : Set ℝ := {t | clock a t ≤ v}

/-- Uniform threshold integral over precisely the clock sublevel set. -/
def lowIntegral (a v : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (lowSet a v).indicator F t

def lowMass (a v : ℝ) : ℝ := lowIntegral a v (fun _ => 1)

def lowMean (a v : ℝ) : ℝ := lowIntegral a v (clock a) / lowMass a v

private theorem continuous_clock (a : ℝ) : Continuous (clock a) := by unfold clock; fun_prop

private theorem masked_integrable {a v : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 1) :
    IntervalIntegrable ((lowSet a v).indicator F) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hF ⊢
  exact hF.indicator (measurableSet_le (continuous_clock a).measurable measurable_const)

private theorem sub_integrable {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : IntervalIntegrable F volume l r := by
  apply hF.mono_set
  rw [uIcc_of_le hlr, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hl hr

theorem clock_reflect (a t : ℝ) : clock a (1-t) = clock a t := by unfold clock; ring

theorem clock_le_peak {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : clock a t ≤ a/4 := by
  unfold clock
  nlinarith only [mul_nonneg ha (sq_nonneg (t-1/2))]

/-- Left interval primitive, before division by its length. -/
theorem clock_left_integral (a z : ℝ) :
    (∫ t in (0 : ℝ)..z, clock a t) = z*(a*(z/2-z^2/3)) := by
  have poly (t : ℝ) : clock a t = a*t-a*t^2 := by unfold clock; ring
  simp_rw [poly]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The reflected window has exactly the same moment as the left one. -/
theorem clock_reflected_integral (a z : ℝ) :
    (∫ t in (1-z)..1, clock a t) = z*(a*(z/2-z^2/3)) := by
  have hr := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := z) (clock a) 1
  simpa only [sub_zero, clock_reflect, clock_left_integral] using hr.symm

/-- Characterize the retained threshold intervals. A cut at or above the
maximum clock value retains the entire interval, represented by z=1/2. -/
theorem exists_cut_width {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧
      ((a ≤ 4*v ∧ z=1/2) ∨ (4*v<a ∧ z<1/2 ∧ clock a z=v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ∈ lowSet a v ↔ t ≤ z ∨ 1-z ≤ t) := by
  by_cases hall : a ≤ 4*v
  · refine ⟨1/2,by norm_num,le_rfl,Or.inl ⟨hall,rfl⟩,?_⟩
    intro t _
    constructor
    · intro _
      by_cases h : t ≤ 1/2
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · intro _
      change clock a t ≤ v
      linarith only [clock_le_peak ha t, hall]
  · have ha' : 0 < a := by linarith
    have hv' : v ∈ Icc (clock a 0) (clock a (1/2)) := by
      change clock a 0 ≤ v ∧ v ≤ clock a (1/2)
      constructor <;> unfold clock <;> nlinarith
    obtain ⟨z,hz,hcut⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
      (continuous_clock a).continuousOn hv'
    have hz0 : 0 < z := by
      apply lt_of_le_of_ne hz.1
      rintro rfl
      simp [clock] at hcut
      linarith
    have hz2 : z < 1/2 := by
      apply lt_of_le_of_ne hz.2
      rintro rfl
      unfold clock at hcut
      nlinarith
    refine ⟨z,hz0,hz.2,Or.inr ⟨lt_of_not_ge hall,hz2,hcut⟩,?_⟩
    intro t _
    change clock a t ≤ v ↔ _
    rw [← hcut, ← sub_nonpos, show clock a t - clock a z = a*((t-z)*(1-z-t)) by unfold clock; ring]
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge h) (mul_pos ha' (mul_pos (sub_pos.mpr h'.1) (sub_pos.mpr h'.2)))
    · rintro (h | h)
      · exact mul_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (by linarith))
      · exact mul_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (by linarith))

/-- Integrate an arbitrary Lebesgue-integrable profile over its two retained
pieces. The middle contribution is zero almost everywhere, including z=1/2. -/
theorem lowIntegral_eq_two_edges {a v z : ℝ} (hz : 0 ≤ z) (hz2 : z ≤ 1/2)
    (shape : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ lowSet a v ↔ t ≤ z ∨ 1-z ≤ t)
    (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1) :
    lowIntegral a v F = (∫ t in (0 : ℝ)..z, F t) + ∫ t in (1-z)..1, F t := by
  let B := (lowSet a v).indicator F
  have hB : IntervalIntegrable B volume 0 1 := masked_integrable hF
  have left : (∫ t in (0 : ℝ)..z, B t) = ∫ t in (0 : ℝ)..z, F t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hz
    intro t ht
    exact indicator_of_mem ((shape t ⟨ht.1.le,by linarith [ht.2]⟩).2 (Or.inl ht.2.le)) F
  have mid : (∫ t in z..(1-z), B t) = 0 := by
    calc
      _ = ∫ _t in z..(1-z), (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro t ht
        apply indicator_of_notMem
        rw [shape t ⟨by linarith [ht.1],by linarith [ht.2]⟩]
        exact not_or.mpr ⟨not_le.mpr ht.1,not_le.mpr ht.2⟩
      _ = _ := by simp
  have right : (∫ t in (1-z)..1, B t) = ∫ t in (1-z)..1, F t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro t ht
    exact indicator_of_mem ((shape t ⟨by linarith [ht.1],ht.2.le⟩).2 (Or.inr ht.1.le)) F
  have h₀ := sub_integrable hB (l:=0) (r:=z) le_rfl hz (by linarith)
  have h₁ := sub_integrable hB (l:=z) (r:=1-z) hz (by linarith) (by linarith)
  have h₂ := sub_integrable hB (l:=1-z) (r:=1) (by linarith) (by linarith) le_rfl
  change (∫ t in (0:ℝ)..1, B t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.trans h₁) h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, left, mid, right, add_zero]

/-- Uniform conditional mean and positive retained mass for the actual sublevel event. -/
theorem low_mass_and_mean {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/2 ∧
      ((a ≤ 4*v ∧ z=1/2) ∨ (4*v<a ∧ z<1/2 ∧ clock a z=v)) ∧
      lowMass a v = 2*z ∧ lowMean a v = a*(z/2-z^2/3) := by
  obtain ⟨z,hz,hz2,hcases,hshape⟩ := exists_cut_width ha hv
  have mass : lowMass a v = 2*z := by
    rw [lowMass,lowIntegral_eq_two_edges hz.le hz2 hshape _ (continuous_const.intervalIntegrable _ _)]
    simp [intervalIntegral.integral_const]
    ring
  have num := lowIntegral_eq_two_edges hz.le hz2 hshape _ ((continuous_clock a).intervalIntegrable _ _)
  rw [clock_left_integral, clock_reflected_integral] at num
  refine ⟨z,hz,hz2,hcases,mass,?_⟩
  rw [lowMean,num,mass]
  field_simp
  ring

theorem lowMass_pos {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) : 0 < lowMass a v := by
  obtain ⟨z,hz,_,_,hm,_⟩ := low_mass_and_mean ha hv
  rw [hm]
  positivity

theorem lowMean_full {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hfull : a ≤ 4*v) :
    lowMass a v = 1 ∧ lowMean a v = a/6 := by
  obtain ⟨z,_,_,(⟨_,rfl⟩ | ⟨h,_,_⟩),hm,hμ⟩ := low_mass_and_mean ha hv
  · constructor <;> linarith only [hm,hμ]
  · exact (not_lt_of_ge hfull h).elim

/-- The sharp factor and its entire equality locus, also valid at a=0. -/
theorem truncated_two_thirds {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    lowMean a v ≤ 2*v/3 ∧ (lowMean a v = 2*v/3 ↔ a = 4*v) := by
  obtain ⟨z,hz,_,(⟨hall,rfl⟩ | ⟨hpart,hz2,hcut⟩),_,hμ⟩ := low_mass_and_mean ha hv
  · rw [hμ]
    constructor
    · linarith
    · constructor <;> intro h <;> linarith
  · have gap : 2*v/3 - lowMean a v = a*z*(1-2*z)/6 := by rw [hμ, ← hcut]; unfold clock; ring
    have ha' : 0<a := by linarith
    have hz' : 0<1-2*z := by linarith
    have pos : 0 < a*z*(1-2*z)/6 := by positivity
    have lt : lowMean a v < 2*v/3 := by linarith only [gap,pos]
    exact ⟨lt.le, iff_of_false lt.ne (ne_of_gt hpart)⟩

/-- The least universal coefficient is two thirds, witnessed already by
the clock amplitude four and threshold one. -/
theorem uniform_coefficient_iff (c : ℝ) :
    (∀ a v : ℝ, 0 ≤ a → 0 < v → lowMean a v ≤ c*v) ↔ 2/3 ≤ c := by
  constructor
  · intro h
    have edge := ((truncated_two_thirds (a:=4) (v:=1) (by norm_num) (by norm_num)).2).2 (by norm_num)
    have atFour := h 4 1 (by norm_num) (by norm_num)
    linarith only [edge,atFour]
  · intro hc a v ha hv
    have h := mul_le_mul_of_nonneg_right hc hv.le
    linarith only [h,(truncated_two_thirds ha hv).1]

private theorem lowIntegral_affine (a v A B : ℝ) :
    lowIntegral a v (fun t => A-B*clock a t) =
      A*lowMass a v-B*lowIntegral a v (clock a) := by
  let S := lowSet a v
  have h (t : ℝ) : S.indicator (fun s => A-B*clock a s) t =
      A*S.indicator (fun _ => (1:ℝ)) t - B*S.indicator (clock a) t := by
    by_cases ht : t ∈ S <;> simp [ht]
  have h₁ : IntervalIntegrable (S.indicator (fun _ => (1:ℝ))) volume 0 1 :=
    masked_integrable (continuous_const.intervalIntegrable _ _)
  have h₂ : IntervalIntegrable (S.indicator (clock a)) volume 0 1 :=
    masked_integrable ((continuous_clock a).intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..1, S.indicator _ t) = _
  simp_rw [h]
  rw [intervalIntegral.integral_sub (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- The affine input is needed only on the low-clock event and can be negative
at some retained thresholds. Its exact conditional-mean contribution survives. -/
theorem retained_affine_bound {a v A B : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 1)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, clock a t ≤ v → A-B*clock a t ≤ D t) :
    lowMass a v * (A-B*lowMean a v) ≤ lowIntegral a v D := by
  have hline : IntervalIntegrable (fun t => A-B*clock a t) volume 0 1 :=
    (continuous_const.sub (continuous_const.mul (continuous_clock a))).intervalIntegrable _ _
  have bound : lowIntegral a v (fun t => A-B*clock a t) ≤ lowIntegral a v D := by
    apply intervalIntegral.integral_mono_on zero_le_one (masked_integrable hline) (masked_integrable hD)
    intro t ht
    by_cases hs : t ∈ lowSet a v
    · simpa only [indicator_of_mem hs] using lo t ht hs
    · simp [indicator_of_notMem hs]
  rw [lowIntegral_affine] at bound
  apply le_trans (le_of_eq ?_) bound
  have hm := (lowMass_pos ha hv).ne'
  rw [lowMean]
  field_simp

/-- The integral of the low-clock deficit alone has the sharp affine floor. -/
theorem retained_affine_two_thirds {a v A B : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hB : 0 ≤ B)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 1)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, clock a t ≤ v → A-B*clock a t ≤ D t) :
    lowMass a v * (A-2*B*v/3) ≤ lowIntegral a v D := by
  apply le_trans _ (retained_affine_bound ha hv D hD lo)
  apply mul_le_mul_of_nonneg_left _ (lowMass_pos ha hv).le
  have h := mul_le_mul_of_nonneg_left (truncated_two_thirds ha hv).1 hB
  linarith only [h]

/-- Integrate the affine lower estimate and join it to the middle interval,
where a separate calculation only has to show nonnegativity. -/
theorem integrated_affine_join {a v A B : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hB : 0 ≤ B)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 1)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, clock a t ≤ v → A-B*clock a t ≤ D t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, v < clock a t → 0 ≤ D t) :
    lowMass a v * (A-2*B*v/3) ≤ lowMass a v * (A-B*lowMean a v) ∧
      lowMass a v * (A-B*lowMean a v) ≤ ∫ t in (0:ℝ)..1, D t := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ (lowMass_pos ha hv).le
    have h := mul_le_mul_of_nonneg_left (truncated_two_thirds ha hv).1 hB
    linarith only [h]
  · apply (retained_affine_bound ha hv D hD lo).trans
    apply intervalIntegral.integral_mono_on zero_le_one (masked_integrable hD) hD
    intro t ht
    by_cases hs : t ∈ lowSet a v
    · simp [hs]
    · rw [indicator_of_notMem hs]
      exact hi t ht (lt_of_not_ge hs)

/-- Strict positivity also holds at a zero affine margin when the peak
differs from the cut and the affine slope is strictly negative. -/
theorem integrated_affine_join_pos {a v A B : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hB : 0 < B)
    (hmargin : 2*B*v/3 ≤ A) (hstrict : 2*B*v/3 < A ∨ a ≠ 4*v)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 1)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, clock a t ≤ v → A-B*clock a t ≤ D t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, v < clock a t → 0 ≤ D t) :
    0 < ∫ t in (0:ℝ)..1, D t := by
  have bound := integrated_affine_join ha hv hB.le D hD lo hi
  rcases hstrict with h | h
  · exact (mul_pos (lowMass_pos ha hv) (sub_pos.mpr h)).trans_le (bound.1.trans bound.2)
  · have cut := truncated_two_thirds ha hv
    have strict := lt_of_le_of_ne cut.1 (fun eq => h (cut.2.mp eq))
    have hs := mul_lt_mul_of_pos_left strict hB
    exact (mul_pos (lowMass_pos ha hv) (by linarith only [hs,hmargin] : 0<A-B*lowMean a v)).trans_le bound.2

end Shellsort.JK.Truncation
end

