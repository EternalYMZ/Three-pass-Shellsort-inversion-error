import IdleFirstRms

noncomputable section
namespace Shellsort.JK
open scoped BigOperators

/-- Peeling off all but two trials leaves an integer target. For any such target,
the two-trial absolute deviation is at least twice the one-trial variance. -/
theorem integer_shift_binomial_lower (m : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (z : ℤ) :
    2*t*(1-t) ≤ mean (bernoulliVectorWeight t (m+2))
      (fun x => |(bitCount x : ℝ) + z|) := by
  induction m generalizing z with
  | zero =>
    have form := F09Second.countAverage_eq_sum 2 t (fun k => |(k:ℝ)+z|)
    change 2*t*(1-t) ≤ F09Second.countAverage 2 t (fun k => |(k:ℝ)+z|)
    rw [form]
    norm_num [Finset.sum_range_succ,F09Second.countMass,Nat.choose]
    rcases le_or_gt z (-2) with hl|hl
    · have zz : (z:ℝ)≤ -2 := by exact_mod_cast hl
      rw [abs_of_nonpos (by linarith : (z:ℝ)≤0), abs_of_nonpos (by linarith : 1+(z:ℝ)≤0),
        abs_of_nonpos (by linarith : 2+(z:ℝ)≤0)]
      nlinarith [sq_nonneg (1-t)]
    · by_cases ez : z=(-1)
      · subst z
        norm_num
        nlinarith [sq_nonneg (1-2*t)]
      · have zz : (0:ℝ)≤z := by exact_mod_cast (show (0:ℤ)≤z by omega)
        rw [abs_of_nonneg zz, abs_of_nonneg (by linarith : 0≤1+(z:ℝ)),
            abs_of_nonneg (by linarith : 0≤2+(z:ℝ))]
        nlinarith [sq_nonneg t]
  | succ m ih =>
    change 2*t*(1-t) ≤ mean (bernoulliVectorWeight t ((m+2)+1))
      (fun x => |(bitCount x : ℝ) + z|)
    rw [bernoulli_count_succ_mean t (m+2) (fun k => |(k:ℝ)+z|)]
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih z) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (ih (z+1)) ht.1)
    simp only [Int.cast_add,Int.cast_one] at h
    simp only [Nat.cast_add_one]
    simpa only [add_right_comm, ←add_assoc] using (show _ ≤ _ from (le_trans (le_of_eq
      (show 2*t*(1-t) = (1-t)*(2*t*(1-t))+t*(2*t*(1-t)) by ring)) h))

theorem psi_two_trial_floor {h g : ℕ} (hh : 3≤h) (hg : 0<g) :
    ((g:ℝ)^2-1)/(6*g) ≤ psi h g := by
  have each (j : ℕ) (hj : j ∈ (Finset.range g).erase 0) :
      2*(((j:ℝ)/g)*(1-(j:ℝ)/g)) ≤ referenceArc h g j := by
    have hgR : 0<(g:ℝ) := by exact_mod_cast hg
    have tpos : 0≤(j:ℝ)/g := by positivity
    have tle : (j:ℝ)/g≤1 := (div_le_one hgR).mpr (by
      exact_mod_cast (Finset.mem_range.mp (Finset.mem_erase.mp hj).2).le)
    have step := integer_shift_binomial_lower (h-3) _ ⟨tpos,tle⟩ (-((h*j/g:ℕ):ℤ))
    rw [show (h-3+2:ℕ)=h-1 by omega] at step
    simpa only [referenceArc, sub_eq_add_neg,mul_assoc,Int.cast_neg,Int.cast_natCast] using step
  have sum := Finset.sum_le_sum each
  rw [←Finset.mul_sum, width_variance_sum g hg] at sum
  unfold psi
  linarith only [sum]

/-- A directly decidable short-length region, valid also at the smallest h=3,4.
It combines the two-trial reference floor with the actual mean square after gap h. -/
theorem two_trial_square_sign {n h g : ℕ} (hh : 3≤h) (hg : 0<g)
    (test : (36*(h-1)^2+9*n*h)*g^2 ≤ (g^2-1)^2) : meanLast n h g ≤ n*psi h g := by
  have hR : (1:ℝ) ≤ h := by exact_mod_cast (show 1≤h by omega)
  have gR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have g2 : 1≤g^2 := Nat.one_le_pow _ _ hg
  have lower := psi_two_trial_floor hh hg
  have casted : (36*((h:ℝ)-1)^2+9*(n:ℝ)*h)*g^2≤((g:ℝ)^2-1)^2 := by
    exact_mod_cast (by simpa only [Nat.cast_sub (show 1 ≤ h by omega),Nat.cast_sub g2,
      Nat.cast_pow,Nat.cast_one] using (show
        (36*((h-1:ℕ):ℝ)^2+9*(n:ℝ)*h)*g^2≤((g^2-1:ℕ):ℝ)^2 by exact_mod_cast test) :
        (36*((h:ℝ)-1)^2+9*(n:ℝ)*h)*g^2≤((g:ℝ)^2-1)^2)
  have sq := Real.sq_sqrt (show 0 ≤ ((h:ℝ)-1)^2+(n:ℝ)*h/4 by positivity)
  have gt : (0:ℝ)<6*g := by positivity
  have inv : Real.sqrt (((h:ℝ)-1)^2+(n:ℝ)*h/4) ≤ ((g:ℝ)^2-1)/(6*g) := by
    apply (le_div_iff₀ gt).mpr
    apply (sq_le_sq₀ (by positivity) (by nlinarith [sq_nonneg ((g:ℝ)-1)] )).mp
    nlinarith only [casted,congrArg (fun x : ℝ => 36*(g:ℝ)^2*x) sq]
  exact (first_active_last_rms n h g (by omega)).trans
    (mul_le_mul_of_nonneg_left (inv.trans lower) (Nat.cast_nonneg _))

end Shellsort.JK
