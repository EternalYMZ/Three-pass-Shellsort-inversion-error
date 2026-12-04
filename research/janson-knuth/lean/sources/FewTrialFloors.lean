import TwoTrialFloor

/-! Integer-center absolute deviations of three and four Bernoulli trials. -/
noncomputable section
namespace Shellsort.JK
open scoped BigOperators

private theorem lift_floor (n : ℕ) (t c : ℝ) (ht : t∈Set.Icc 0 1)
    (base : ∀ z : ℤ, c ≤ mean (bernoulliVectorWeight t n)
      (fun x => |(bitCount x : ℝ)+z|)) (a : ℕ) (z : ℤ) :
    c ≤ mean (bernoulliVectorWeight t (a+n)) (fun x => |(bitCount x : ℝ)+z|) := by
  induction a generalizing z with
  | zero => rw [Nat.zero_add]; exact base z
  | succ a ih =>
    rw [Nat.succ_add]
    rw [bernoulli_count_succ_mean t (a+n) (fun k => |(k:ℝ)+z|)]
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih z) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (ih (z+1)) ht.1)
    simp only [Int.cast_add,Int.cast_one] at h
    simp only [Nat.cast_add_one]
    simpa only [add_right_comm, ←add_assoc] using ((le_of_eq
      (show c = (1-t)*c+t*c by ring)).trans h)

private theorem three_poly (t : ℝ) (ht : t∈Set.Icc 0 1) :
    9*t*(1-t)/4 ≤ 1-3*t+6*t^2-2*t^3 := by
  by_cases lo : t≤2/3
  · nlinarith only [sq_nonneg (1-21*t/8),
      mul_nonneg (sq_nonneg t) (show 0 ≤ 87/64-2*t by linarith)]
  · nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2),
      mul_nonneg (show 0≤t-2/3 by linarith) (show 0≤25*t/4-13/12 by linarith)]

private theorem four_poly (t : ℝ) (ht : t∈Set.Icc 0 1) :
    3*t*(1-t) ≤ 1-4*t+12*t^2-8*t^3+2*t^4 := by
  by_cases lo : t≤1/3
  · nlinarith only [sq_nonneg (1-7*t/2), sq_nonneg (t^2),
      mul_nonneg (sq_nonneg t) (show 0≤11/4-8*t by linarith)]
  · nlinarith only [sq_nonneg ((t-1/3)^2),
      mul_nonneg (sq_nonneg (t-1/3)) (show 0≤25/3-16/3*(t-1/3) by linarith [ht.2]),
      show 0≤t-1/3 by linarith]

private theorem third_trial_base (t : ℝ) (ht : t∈Set.Icc 0 1) (z : ℤ) :
    9*t*(1-t)/4 ≤ mean (bernoulliVectorWeight t 3) (fun x => |(bitCount x:ℝ)+z|) := by
  change _ ≤ F09Second.countAverage 3 t (fun k => |(k:ℝ)+z|)
  rw [F09Second.countAverage_eq_sum]
  norm_num [Finset.sum_range_succ,F09Second.countMass,Nat.choose]
  by_cases hi : 0≤z
  · have hz : (0:ℝ)≤z := by exact_mod_cast hi
    rw [abs_of_nonneg hz,abs_of_nonneg (by linarith : 0≤1+(z:ℝ)),
      abs_of_nonneg (by linarith : 0≤2+(z:ℝ)),abs_of_nonneg (by linarith : 0≤3+(z:ℝ))]
    nlinarith [sq_nonneg t,ht.1]
  by_cases lo : z≤ -3
  · have hz : (z:ℝ) ≤ -3 := by exact_mod_cast lo
    rw [abs_of_nonpos (by linarith : (z:ℝ)≤0),abs_of_nonpos (by linarith : 1+(z:ℝ)≤0),
      abs_of_nonpos (by linarith : 2+(z:ℝ)≤0),abs_of_nonpos (by linarith : 3+(z:ℝ)≤0)]
    nlinarith [sq_nonneg (1-t),ht.2]
  have c1 := three_poly t ht
  have c2 := three_poly (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have : z = -1 ∨ z = -2 := by omega
  rcases this with rfl|rfl <;> norm_num <;> nlinarith only [c1,c2]

private theorem fourth_trial_base (t : ℝ) (ht : t∈Set.Icc 0 1) (z : ℤ) :
    3*t*(1-t) ≤ mean (bernoulliVectorWeight t 4) (fun x => |(bitCount x:ℝ)+z|) := by
  change _ ≤ F09Second.countAverage 4 t (fun k => |(k:ℝ)+z|)
  rw [F09Second.countAverage_eq_sum]
  norm_num [Finset.sum_range_succ,F09Second.countMass,Nat.choose]
  by_cases hi : 0≤z
  · have hz : (0:ℝ)≤z := by exact_mod_cast hi
    rw [abs_of_nonneg hz,abs_of_nonneg (by linarith : 0≤1+(z:ℝ)),
      abs_of_nonneg (by linarith : 0≤2+(z:ℝ)),abs_of_nonneg (by linarith : 0≤3+(z:ℝ)),
      abs_of_nonneg (by linarith : 0≤4+(z:ℝ))]
    nlinarith [sq_nonneg t,ht.1]
  by_cases lo : z≤ -4
  · have hz : (z:ℝ) ≤ -4 := by exact_mod_cast lo
    rw [abs_of_nonpos (by linarith : (z:ℝ)≤0),abs_of_nonpos (by linarith : 1+(z:ℝ)≤0),
      abs_of_nonpos (by linarith : 2+(z:ℝ)≤0),abs_of_nonpos (by linarith : 3+(z:ℝ)≤0),
      abs_of_nonpos (by linarith : 4+(z:ℝ)≤0)]
    nlinarith [sq_nonneg (1-t),ht.2]
  have c1 := four_poly t ht
  have c3 := four_poly (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have c2 := mul_nonneg (sq_nonneg (2*t-1))
    (show 0≤2+t*(1-t) by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have : z = -1 ∨ z = -2 ∨ z = -3 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num <;> nlinarith only [c1,c2,c3]

private theorem width_floor {h g b : ℕ} (hb : b≤h-1) (hg : 0<g) (c : ℝ)
    (base : ∀ t∈Set.Icc (0:ℝ) 1, ∀ z : ℤ, c*(t*(1-t)) ≤ mean
      (bernoulliVectorWeight t b) (fun x => |(bitCount x:ℝ)+z|)) :
    c * (((g:ℝ)^2-1)/(6*g))/2 ≤ psi h g := by
  have each (j : ℕ) (hj : j ∈ (Finset.range g).erase 0) :
      c*(((j:ℝ)/g)*(1-(j:ℝ)/g)) ≤ referenceArc h g j := by
    have gp : (0:ℝ)<g := by exact_mod_cast hg
    have ht : (j:ℝ)/g ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one gp).mpr
      (by exact_mod_cast (Finset.mem_range.mp (Finset.mem_erase.mp hj).2).le)⟩
    have w := lift_floor b _ _ ht (base _ ht) (h-1-b) (-((h*j/g:ℕ):ℤ))
    rw [Nat.sub_add_cancel hb] at w
    simpa only [referenceArc, sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] using w
  have s := Finset.sum_le_sum each
  rw [←Finset.mul_sum,width_variance_sum g hg] at s
  exact div_le_div_of_nonneg_right s (by norm_num)

theorem psi_four_source_floor {h g : ℕ} (hh : 4≤h) (hg : 0<g) :
    3/16*(((g:ℝ)^2-1)/g) ≤ psi h g := by
  have b := width_floor (b:=3) (h:=h) (by omega) hg (9/4) (fun t ht z => by
    convert third_trial_base t ht z using 1; ring)
  apply le_trans (le_of_eq _) b
  field_simp
  ring

theorem psi_five_source_floor {h g : ℕ} (hh : 5≤h) (hg : 0<g) :
    (((g:ℝ)^2-1)/g)/4 ≤ psi h g := by
  have b := width_floor (b:=4) (h:=h) (by omega) hg 3 (fun t ht z => by
    simpa only [mul_assoc] using fourth_trial_base t ht z)
  apply le_trans (le_of_eq _) b
  field_simp
  ring

end Shellsort.JK
