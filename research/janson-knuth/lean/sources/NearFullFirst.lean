import PassPerturbation
import IdleFirstEventual

noncomputable section
namespace Shellsort.JK
open Filter Real
open scoped Topology

/-- For any fixed second gap ≥4, the actual sign holds once the
first pass has o(√h) extra positions beyond the first h slots. -/
theorem near_full_first_eventually {g : ℕ} (hg : 4≤g) (k : ℕ → ℕ)
    (thin : Tendsto (fun h : ℕ => (k h:ℝ)/sqrt h) atTop (𝓝 0)) :
    ∀ᶠ h : ℕ in atTop, meanLast (h+k h) h g ≤ (h+k h:ℕ)*psi h g := by
  have gp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have grow : Tendsto (fun h : ℕ => sqrt (h:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have eps : Tendsto (fun h : ℕ => 2*(g:ℝ)/sqrt h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have bound := ((tendsto_const_nhds (x:=sqrt g/4)).add eps).add
    (thin.const_mul (sqrt g/4+3*g))
  simp only [mul_zero,add_zero] at bound
  have cmp := bound.eventually_lt (fixed_reference_limit g (by omega)) (fixed_reference_coefficient_strict hg)
  filter_upwards [cmp,eventually_ge_atTop 1] with h eq hh
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  have hroot : 0<sqrt (h:ℝ) := sqrt_pos.mpr hp
  let z := k h
  have cap : (g:ℝ)*sqrt ((h+z)/g:ℕ) ≤ sqrt (g:ℝ)*sqrt (h+z:ℕ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤(((h+z)/g:ℕ):ℝ)),
      Real.sq_sqrt gp.le,Real.sq_sqrt (Nat.cast_nonneg (h+z) (α:=ℝ))]
    have q : (((h+z)/g:ℕ):ℝ)*g ≤ (h+z:ℕ) := by exact_mod_cast (Nat.div_mul_le_self (h+z) g)
    nlinarith only [mul_le_mul_of_nonneg_left q gp.le]
  have sub : sqrt (h+z:ℕ) ≤ sqrt h + z := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have zp : (z:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) z
    push_cast
    nlinarith only [Real.sq_sqrt hp.le, zp, mul_nonneg (sqrt_nonneg (h:ℝ)) (Nat.cast_nonneg z (α:=ℝ))]
  have abs := cap.trans (mul_le_mul_of_nonneg_left sub (sqrt_nonneg _))
  apply (short_first_perturbation h z g (by omega) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change sqrt g/4+2*(g:ℝ)/sqrt h+(sqrt g/4+3*g)*((z:ℝ)/sqrt h)<psi h g/sqrt h at eq
  have margin := (lt_div_iff₀ hroot).mp eq
  rw [add_mul,add_mul,div_mul_cancel₀ _ hroot.ne',mul_assoc,div_mul_cancel₀ _ hroot.ne'] at margin
  linarith only [margin,abs]

/-- This covers every sufficiently large length h+k for fixed k>0,
including coprime choices of h; the sorting execution has both gaps active. -/
theorem near_full_first_fixed_surplus {g : ℕ} (hg : 4≤g) (k : ℕ) :
    ∀ᶠ h : ℕ in atTop, meanLast (h+k) h g ≤ (h+k:ℕ)*psi h g :=
  near_full_first_eventually hg (fun _ => k) (tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

end Shellsort.JK
