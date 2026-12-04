import ShallowPhysical
import FirstConjecture

noncomputable section
namespace Shellsort.JK
open Finset Real FirstError
open scoped BigOperators

/-- Interpolating the uniform one-sided bound with attenuation yields a
tail envelope of order h^(1/4), uniformly in the array length. -/
theorem signed_fourier_tail {n N : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) :
    let m : ℝ := (n/(N+1):ℕ)
    let x := sqrt (sqrt ((N:ℝ)+1))
    deviation N g ell i t ≤ 3*(g:ℝ)*x*exp (-4*(m/(2*(g:ℝ)^2))*t*(1-t)) := by
  let _ : NeZero g := ⟨hg.ne'⟩
  let m := n/(N+1)
  let x := sqrt (sqrt ((N:ℝ)+1))
  let z := exp (-4*((m:ℝ)/(2*(g:ℝ)^2))*t*(1-t))
  let D := deviation N g ell i t
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have g1 : (1:ℝ)≤g := by exact_mod_cast hg
  have x0 : 0≤x := sqrt_nonneg _
  have x2 : x^2=sqrt ((N:ℝ)+1) := Real.sq_sqrt (sqrt_nonneg _)
  have z0 : 0≤z := (exp_pos _).le
  have cap : D≤3 := (shallow_deviation_bounds hN g ell i t ht hg hc hl).1
  let d := (∑ k ∈ (univ : Finset (ZMod g)).erase 0,
    exp (-(m:ℝ)*t*(1-t)*Spectrum.attenuation k))/2
  have H := deviation_bound g ell i t d ht hg hc hl (fun y s => physical_hit_modes g ell i y s t ht hc hl.le)
  rw [Real.sqrt_mul (by positivity : 0≤3*(N:ℝ)),Real.sqrt_mul (by norm_num : (0:ℝ)≤3)] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left (sqrt_mode_sum_le (g:=g) m ht) (by positivity))
  have ez : z^2=exp (-4*(m:ℝ)/(g:ℝ)^2*t*(1-t)) := by
    dsimp [z]; rw [sq,←Real.exp_add]; congr 1; ring
  have term (j : ℕ) (hj : j∈Ico 1 g) :
      exp (-4*(m:ℝ)*(j:ℝ)^2/(g:ℝ)^2*t*(1-t)) ≤ z^2 := by
    rw [ez]
    apply exp_le_exp.mpr
    have j1 : (1:ℝ)≤j := by exact_mod_cast (mem_Ico.mp hj).1
    have inc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_le_pow₀ j1 (n:=2)) (Nat.cast_nonneg m (α:=ℝ)))
      (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (g:ℝ)))
    simp only [div_eq_mul_inv] at inc ⊢
    nlinarith only [inc]
  have sum := sum_le_sum term
  have card : ((Ico 1 g).card:ℝ) ≤ g := by simp
  have sumcap := sum.trans (le_trans (by simp : (∑ _j ∈ Ico 1 g, z^2) ≤ ((Ico 1 g).card:ℝ)*z^2)
    (mul_le_mul_of_nonneg_right card (sq_nonneg z)))
  have product := H'.trans (mul_le_mul_of_nonneg_left sumcap (by positivity))
  have amplitude : sqrt 3*sqrt N ≤ 2*x^2 := by
    rw [x2]
    exact mul_le_mul (by rw [sqrt_le_iff]; norm_num) (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _) (by norm_num)
  have Dlow : D ≤ 2*x^2*(g*z^2) := (le_abs_self _).trans (product.trans
    (mul_le_mul_of_nonneg_right amplitude (by positivity)))
  change D ≤ 3*(g:ℝ)*x*z
  by_cases neg : D≤0
  · exact neg.trans (by positivity)
  have Dpos := le_of_not_ge neg
  apply (sq_le_sq₀ Dpos (by positivity)).mp
  have budget := mul_le_mul cap Dlow Dpos (by norm_num : (0:ℝ)≤3)
  have slack := mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg z))
    (mul_nonneg gp.le (show 0≤9*(g:ℝ)-6 by linarith))
  nlinarith only [budget,slack]

end Shellsort.JK
