import ConjectureScope
import ThreeStrict
import ResidueQuotientLower

/-! A uniform residual-inversion budget, including the shifts already paid by
both nonfinal passes. All three terms refer to the same initial permutation. -/
noncomputable section
namespace Shellsort.JK

theorem meanLast_with_paid_passes (n h g : ℕ) (hh : 0<h) (hg : 0<g) :
    meanLast n h g +
      uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ)) +
      uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh : ℝ)) ≤
      (n:ℝ)*(n-1:ℝ)/4 := by
  have bound (p : RankPlacement n) :
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ) +
        (gapInsertionCost (gapSort p h) g hg : ℝ) + (gapInsertionCost p h hh : ℝ) ≤
        (gapInsertionCost p 1 (by decide) : ℝ) := by
    simp only [gapInsertionCost_eq_gapInversions]
    exact_mod_cast (Nat.le_trans
      (Nat.add_le_add_right (ResidueQuotientLower.gap_sort_inversion_drop (gapSort p h) g) _)
      (ResidueQuotientLower.gap_sort_inversion_drop p h))
  have av := uniformAverage_mono _ _ bound
  rw [uniformAverage_add, uniformAverage_add,
      uniform_firstPassCost_quotient_remainder n 1 (by decide)] at av
  simpa [meanLast, Nat.mod_one] using av

private theorem meanLast_plus_first (n h g : ℕ) (hh : 0<h) (hg : 0<g) :
    meanLast n h g +
      uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh : ℝ)) ≤
      (n:ℝ)*(n-1:ℝ)/4 := by
  have a := meanLast_with_paid_passes n h g hh hg
  have z := uniformAverage_mono (fun _ : RankPlacement n => (0:ℝ))
    (fun p => (gapInsertionCost (gapSort p h) g hg : ℝ)) (fun _ => by positivity)
  rw [uniformAverage_const] at z
  linarith

theorem meanLast_le_initial (n h g : ℕ) (hh : 0<h) (hg : 0<g) :
    meanLast n h g ≤ (n:ℝ)*(n-1:ℝ)/4 := by
  have a := meanLast_plus_first n h g hh hg
  have z := uniformAverage_mono (fun _ : RankPlacement n => (0:ℝ))
    (fun p => (gapInsertionCost p h hh : ℝ)) (fun _ => by positivity)
  rw [uniformAverage_const] at z
  linarith

/-- Uses integer arithmetic on the gap data alone; the second pass is given
no credit in this sufficient test. -/
theorem sign_of_reference_count {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (check : n*(n-1)*g^(h-1) ≤ 2*n*Certified.referenceNumerator h g +
       (h*(n/h)*(n/h-1)+2*(n%h)*(n/h))*g^(h-1)) :
    meanLast n h g ≤ n*psi h g := by
  let q := n/h
  have castCheck : (n:ℝ)*((n:ℝ)-1)*(g:ℝ)^(h-1) ≤
        2*n*(Certified.referenceNumerator h g:ℝ) +
        ((h:ℝ)*(q:ℝ)*((q-1:ℕ):ℝ)+2*(n%h:ℕ)*(q:ℝ))*(g:ℝ)^(h-1) := by
    have orig := (Nat.cast_le (α:=ℝ)).mpr check
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at orig
    rw [Nat.cast_sub (show 1≤n by omega), Nat.cast_one] at orig
    exact orig
  have fix : (q:ℝ)*((q-1:ℕ):ℝ) = (q:ℝ)*((q:ℝ)-1) := by
    cases q with
    | zero => simp
    | succ k => push_cast; ring
  have ref := (eq_div_iff (by positivity : (g:ℝ)^(h-1) ≠ 0)).mp
    (Certified.psi_integer h g hg)
  have budget := meanLast_plus_first n h g hh hg
  rw [uniform_firstPassCost_quotient_remainder n h hh] at budget
  change meanLast n h g + ((h:ℝ)*q*((q:ℝ)-1)+2*(n%h:ℕ)*q)/4 ≤ _ at budget
  apply le_of_mul_le_mul_right (a:=(g:ℝ)^(h-1)) _ (by positivity)
  linear_combination (norm := ring_nf) (budget * ((g:ℝ)^(h-1))) + castCheck/4 +
    ((h:ℝ)*(g:ℝ)^(h-1)/4)*fix - ((n:ℝ)/2)*ref; norm_num

theorem sign_of_short_square {n h g : ℕ} (hn : 0<n) (hh : 2≤h) (hg : 2≤g)
    (size : 100*(n-1)^2 ≤ g^2*h) : meanLast n h g ≤ n*psi h g := by
  have m : (100:ℝ)*((n:ℝ)-1)^2 ≤ (g:ℝ)^2*h := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (show 1≤n by omega), Nat.cast_one] using
        (Nat.cast_le (α:=ℝ)).mpr size
  have sq : (10*((n:ℝ)-1))^2 ≤ ((g:ℝ)*Real.sqrt h)^2 := by
    rw [mul_pow _ (Real.sqrt _) 2, Real.sq_sqrt (by positivity)]
    linarith only [m]
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have cmp := (sq_le_sq₀ (by linarith : 0≤10*((n:ℝ)-1)) (by positivity)).mp sq
  exact (meanLast_le_initial n h g (by omega) (by omega)).trans
    (by have b := psi_sqrt_lower hh hg
        have s : ((n:ℝ)-1)/4 ≤ psi h g := by linarith
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left s (Nat.cast_nonneg n))

/-- For at least sixteen sources even the entire initial inversion mean is
small enough when the second pass is idle. -/
theorem sign_of_idle_second_large_h {n h g : ℕ} (hh : 16≤h) (hg : 2≤g) (idle : n≤g) :
    meanLast n h g ≤ n*psi h g := by
  let s := Real.sqrt (1+3*((h:ℝ)-1)/2)
  have hr : (16:ℝ)≤h := by exact_mod_cast hh
  have gr : (2:ℝ)≤g := by exact_mod_cast hg
  have sp : 0<s := Real.sqrt_pos.2 (by linarith)
  have sq : s^2=1+3*((h:ℝ)-1)/2 := Real.sq_sqrt (by linarith)
  have rel : 3*s ≤ (h:ℝ)-1 := (sq_le_sq₀ (by positivity) (by linarith)).mp (by
    nlinarith only [sq,mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0≤2*(h:ℝ)+1)])
  have gs : (g:ℝ)*((g:ℝ)-1) ≤ (g:ℝ)^2-1 := by nlinarith
  have mult := mul_le_mul rel gs (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0≤(g:ℝ)-1)) (by linarith)
  have b := psi_variance_lower (by omega : 2≤h) hg
  change _ ≤ s*psi h g at b
  have bound : ((g:ℝ)-1)/4 ≤ psi h g := by
    apply le_of_mul_le_mul_left (a:=s) _ sp
    apply le_trans _ b
    apply (le_div_iff₀ (by positivity : 0<(12:ℝ)*g)).mpr
    linarith only [mult]
  have nr : (n:ℝ)≤g := by exact_mod_cast idle
  have b' : ((n:ℝ)-1)/4 ≤ psi h g := by linarith
  exact (meanLast_le_initial n h g (by omega) (by omega)).trans
    (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left b' (Nat.cast_nonneg n))

def ImprovedRegion (n h g : ℕ) : Prop :=
  KernelRegion n h g ∨ g=3 ∨ 100*(n-1)^2 ≤ g^2*h ∨ (16≤h ∧ n≤g)

theorem actual_sign_improved_region {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (covered : ImprovedRegion n h g) : meanLast n h g ≤ n*psi h g := by
  by_cases unit : h=1 ∨ g=1
  · exact (unit_gap_equality unit).le
  rcases covered with old | rfl | short | idle
  · exact actual_sign_in_region hh hg hc old
  · exact (ThreePhase.true_cost_second_three_strict n h hn (by omega) hc).le
  · exact sign_of_short_square hn (by omega) (by omega) short
  · exact sign_of_idle_second_large_h idle.1 (by omega) idle.2

theorem conjecture_iff_uncovered : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → 3≤h → 4≤g → h.Coprime g → min h g<n →
      g^2<3600*n → g^2*h<100*(n-1)^2 → (h<16 ∨ g<n) → meanLast n h g ≤ n*psi h g := by
  constructor
  · intro full n h g hn hh hg hc _ _ _ _
    exact full n h g hn (by omega) (by omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : ImprovedRegion n h g
    · exact actual_sign_improved_region hn hh hg hc reg
    simp only [ImprovedRegion, KernelRegion, not_or, not_and_or, not_le] at reg
    exact pending n h g hn (by omega) (by omega) hc (by tauto) (by tauto) (by tauto) (by tauto)

end Shellsort.JK
end
