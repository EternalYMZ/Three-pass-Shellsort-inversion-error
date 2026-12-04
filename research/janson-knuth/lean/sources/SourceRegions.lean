import TwoTrialFloor
import ResidueQuotientLower

noncomputable section
namespace Shellsort.JK

/-- A useful integral cutoff for h=3 through the entire range of second gaps;
no tabulation of probabilities and no coprimality premise. -/
theorem few_sources_sign {n h g : ℕ} (hh : 3 ≤ h) (hg : 0 < g)
    (short : 36*(h-1)^2+9*n*h+2 ≤ g^2) : meanLast n h g ≤ n*psi h g := by
  apply two_trial_square_sign hh hg
  have pos : 1≤g^2 := Nat.one_le_pow _ _ hg
  have b := Nat.mul_le_mul_right (g^2) short
  zify [pos] at b ⊢
  nlinarith only [b]

theorem first_three_short {n g : ℕ} (hg : 0<g) (hn : 27*n+146≤g^2) :
    meanLast n 3 g ≤ n*psi 3 g := by
  apply few_sources_sign (by decide) hg
  omega

private theorem idle_first_initial_budget {n h : ℕ} (hi : n≤h) (g : ℕ) :
    meanLast n h g ≤ (n:ℝ)*(n-1:ℝ)/4 := by
  unfold meanLast
  simp_rw [gapSort_idle hi]
  have point (p : RankPlacement n) :
      (gapInsertionCost (gapSort p g) 1 (by decide):ℝ) ≤ (gapInsertionCost p 1 (by decide):ℝ) := by
    simp only [gapInsertionCost_eq_gapInversions]
    exact_mod_cast le_trans (Nat.le_add_right _ _) (ResidueQuotientLower.gap_sort_inversion_drop p g)
  have av := uniformAverage_mono _ _ point
  rw [uniform_firstPassCost_quotient_remainder n 1 (by decide)] at av
  simpa [Nat.mod_one] using av

/-- The first pass may have no nontrivial chain at all even though the second pass acts
on arbitrarily long chains. Every second gap >=104 in this region is certified. -/
theorem idle_first_wide {n h g : ℕ} (idle : n≤h) (hh : 2≤h) (hg : 104≤g) :
    meanLast n h g ≤ n*psi h g := by
  by_cases nsmall : n≤g
  · exact lastCost_le_psi_idle hh (by omega) (le_min idle nsmall)
  have h32 : 32≤h := by omega
  have cr : (104:ℝ)≤g := by exact_mod_cast hg
  have nr : (n:ℝ)≤h := by exact_mod_cast idle
  have hr : 0≤(h:ℝ) := by positivity
  have gr : 0≤(g:ℝ) := by positivity
  have lo := psi_sixteenth h32 (show 6≤g by omega)
  by_cases small : 16*n ≤ g^2
  · have s : 16*(n:ℝ) ≤ (g:ℝ)^2 := by exact_mod_cast small
    have step : 4*(n:ℝ) ≤ g*Real.sqrt h := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      have p := mul_le_mul s nr (by positivity : 0≤(n:ℝ)) (sq_nonneg (g:ℝ))
      nlinarith only [p,congrArg (fun x : ℝ => (g:ℝ)^2*x) (Real.sq_sqrt hr)]
    have budget := idle_first_initial_budget idle g
    exact budget.trans (by
      calc (n:ℝ)*(n-1:ℝ)/4 ≤ n*(g*Real.sqrt h/16) := by
            rw [show (n:ℝ)*(n-1:ℝ)/4=(n:ℝ)*((n-1:ℝ)/4) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith only [step]) (Nat.cast_nonneg _)
           _ ≤ _ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _))
  · apply first_idle_sign_of_square idle h32 (by omega)
    have s : g^2≤16*h := le_trans (Nat.le_of_lt (Nat.lt_of_not_ge small)) (Nat.mul_le_mul_left 16 idle)
    have unit : 4096+64*g≤g^2 := by
      have d : 0 ≤ (g:ℤ)-104 := by exact_mod_cast (show (104:ℤ)≤g by exact_mod_cast hg) |> sub_nonneg.mpr
      zify
      nlinarith [mul_nonneg d (show (0:ℤ)≤g+40 by positivity)]
    have t := Nat.mul_le_mul_left h unit
    have s' := Nat.mul_le_mul_left 256 s
    have u := Nat.mul_le_mul_right (64*g) idle
    have gbound : (g-1)^2≤g^2 := Nat.pow_le_pow_left (Nat.sub_le g 1) _
    nlinarith only [t,s',u,gbound]

end Shellsort.JK
