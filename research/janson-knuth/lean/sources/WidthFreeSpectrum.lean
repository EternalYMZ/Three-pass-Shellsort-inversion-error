import SignedFourierTail

noncomputable section
namespace Shellsort.JK
open FirstError Finset Real
open scoped BigOperators

/-- Beyond one diffusion time, summing squared-frequency attenuation costs
a zeta(2) factor independent of the number of second-gap residues. -/
theorem uniform_capped_spectrum {n N : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) :
    let m : ℝ := (n/(N+1):ℕ)
    let H : ℝ := N+1
    deviation N g ell i t ≤ 3*min 1 (4*sqrt H*exp (-4*(m/(2*(g:ℝ)^2))*t*(1-t))) := by
  let _ : NeZero g := ⟨hg.ne'⟩
  let m := n/(N+1)
  let H : ℝ := N+1
  let z := 4*(m:ℝ)/(g:ℝ)^2*t*(1-t)
  let D := deviation N g ell i t
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have z0 : 0≤z := mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2)
  have u1 : 1≤sqrt H := one_le_sqrt.mpr (by dsimp [H]; linarith only [Nat.cast_nonneg N (α:=ℝ)])
  have cap : D≤3 := (shallow_deviation_bounds hN g ell i t ht hg hc hl).1
  have eq : -4*((m:ℝ)/(2*(g:ℝ)^2))*t*(1-t)= -z/2 := by dsimp [z]; ring
  change D≤3*min 1 (4*sqrt H*exp _)
  rw [eq,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤3),mul_one]
  apply le_min cap
  by_cases small : z≤1
  · have lo : 1/2≤exp (-z/2) := (by linarith : (1:ℝ)/2≤ -z/2+1).trans (add_one_le_exp _)
    nlinarith only [cap,mul_le_mul u1 lo (by norm_num : 0≤(1:ℝ)/2) (sqrt_nonneg H)]
  let d := (∑ k ∈ (univ : Finset (ZMod g)).erase 0,
    exp (-(m:ℝ)*t*(1-t)*Spectrum.attenuation k))/2
  have a := deviation_bound g ell i t d ht hg hc hl (fun y s => physical_hit_modes g ell i y s t ht hc hl.le)
  rw [Real.sqrt_mul (by positivity : 0≤3*(N:ℝ)),Real.sqrt_mul (by norm_num : (0:ℝ)≤3)] at a
  have sumBound := a.trans (mul_le_mul_of_nonneg_left (sqrt_mode_sum_le (g:=g) m ht) (by positivity))
  have mode (j : ℕ) (hj : j∈Ico 1 g) :
      exp (-4*(m:ℝ)*(j:ℝ)^2/(g:ℝ)^2*t*(1-t)) ≤ exp (-z)* (1/(j:ℝ)^2) := by
    have jp : (1:ℝ)≤j := by exact_mod_cast (mem_Ico.mp hj).1
    have jj : 1≤(j:ℝ)^2 := one_le_pow₀ jp
    have pos : (0:ℝ)<(j:ℝ)^2 := by linarith
    have logBound := log_le_sub_one_of_pos pos
    have e : exp (-log ((j:ℝ)^2)) = 1/(j:ℝ)^2 := by rw [exp_neg,exp_log pos,one_div]
    rw [←e, ←Real.exp_add]
    apply exp_le_exp.mpr
    have p := mul_nonneg (by linarith : 0≤z-1) (sub_nonneg.mpr jj)
    have id : -4*(m:ℝ)*(j:ℝ)^2/(g:ℝ)^2*t*(1-t) = -z*(j:ℝ)^2 := by dsimp [z]; ring
    rw [id]
    nlinarith only [logBound,p]
  have modes := sum_le_sum mode
  rw [←mul_sum] at modes
  have zeta := hasSum_zeta_two.summable.sum_le_tsum (Ico 1 g) (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at zeta
  have less : ∑ j ∈ Ico 1 g, (1/(j:ℝ)^2) ≤ 3 := zeta.trans (by nlinarith only [mul_self_lt_mul_self pi_pos.le pi_lt_four])
  have control := modes.trans (mul_le_mul_of_nonneg_left less (exp_pos _).le)
  have physical := (le_abs_self _).trans (sumBound.trans (mul_le_mul_of_nonneg_left control (by positivity)))
  have amp : sqrt 3*sqrt N ≤ 2*sqrt H := mul_le_mul (by rw [sqrt_le_iff]; norm_num)
    (sqrt_le_sqrt (by dsimp [H]; linarith)) (sqrt_nonneg _) (by norm_num)
  have weaker : exp (-z)≤exp (-z/2) := exp_le_exp.mpr (by linarith)
  have useAmp := mul_le_mul_of_nonneg_right amp (by positivity : 0≤exp (-z)*3)
  have useExp := mul_le_mul_of_nonneg_left weaker (by positivity : 0≤sqrt H)
  nlinarith only [physical,useAmp,useExp,mul_nonneg (sqrt_nonneg H) (exp_pos (-z/2)).le]

end Shellsort.JK
