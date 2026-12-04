import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod
open scoped BigOperators

/-- The real loss of one step in the physical cyclic character. -/
def attenuation {g : ℕ} [NeZero g] (u : ZMod g) : ℝ := 1-(stdAddChar u).re

theorem character_unit {g : ℕ} [NeZero g] (u : ZMod g) : ‖stdAddChar u‖=1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

theorem attenuation_nonneg {g : ℕ} [NeZero g] (u : ZMod g) : 0≤attenuation u := by
  have h := (le_abs_self (stdAddChar u).re).trans (Complex.abs_re_le_norm (stdAddChar u))
  rw [character_unit] at h
  exact sub_nonneg.mpr h

theorem bernoulli_norm_sq (z : ℂ) (hz : ‖z‖=1) (t : ℝ) :
    ‖1-(t:ℂ)+(t:ℂ)*z‖^2 = 1-2*t*(1-t)*(1-z.re) := by
  have one := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at one
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  nlinarith [congrArg (fun a : ℝ => t^2*a) one]

/-- A scalar Gaussian-type envelope valid on the entire Bernoulli interval.
Its rate retains the actual cyclic frequency; it vanishes for the zero mode. -/
theorem bernoulli_norm_exp {g : ℕ} [NeZero g] (t : ℝ) (u : ZMod g) :
    ‖1-(t:ℂ)+(t:ℂ)*stdAddChar u‖ ≤ Real.exp (-t*(1-t)*attenuation u) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [bernoulli_norm_sq _ (character_unit u), pow_two,←Real.exp_add]
  exact (show 1-2*t*(1-t)*(1-(stdAddChar u).re) ≤
      (-t*(1-t)*attenuation u+-t*(1-t)*attenuation u)+1 by dsimp [attenuation]; ring_nf; rfl).trans
    (Real.add_one_le_exp _)

theorem bernoulli_norm_le_one {g : ℕ} [NeZero g] (u : ZMod g) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) : ‖1-(t:ℂ)+(t:ℂ)*stdAddChar u‖≤1 := by
  apply (bernoulli_norm_exp t u).trans
  apply Real.exp_le_one_iff.mpr
  have := attenuation_nonneg u
  have := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) this
  linarith only [this]

end Shellsort.JK.Spectrum
end
