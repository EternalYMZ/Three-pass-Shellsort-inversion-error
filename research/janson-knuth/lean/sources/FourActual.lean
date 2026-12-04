import FourProbability

noncomputable section
namespace Shellsort.JK.ThreePhase

/-- Positive first moment deficit of the actual four-source mark experiment. -/
theorem actual_first_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < actualMoment m t 0 := by
  have br := (b_range ht).1
  obtain ⟨T,Tm⟩ := tau_range ht
  have e := first_identity m t (powerE t m)
  rw [moment_matches,←norm_eval, power_eval] at e
  have hn := (ray_range ht m).1
  have rest : 0 < 27*(B t+(m:ℝ)*(1-tau t))*‖A t ^m‖^2 := by
    have p : 0≤1-tau t := by linarith
    positivity
  have weighted : 0<B t* actualMoment m t 0 := by linarith only [e,rest]
  exact pos_of_mul_pos_right weighted br.le

private theorem j_actual_link (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    54*(actualMoment m t 1-actualMoment m t 0) = ray (jR m t) (jC m t) (A t^m) 0 := by
  have br := (b_range ht).1.ne'
  have e := j_identity m t (powerE t m)
  rw [moment_matches,moment_matches,←mul_sub] at e
  have R : 9*(B t+3*(m:ℝ)*(1-tau t)*u t)=B t*jR m t := by
    unfold jR
    field_simp
  have E := radial_eval (jR m t) 0 t (cJ m t) (powerE t m)
  have ce : evaluated (cJ m t) = jC m t := coeff_eval _ _
  simp only [mul_zero,power_eval,ce] at E
  rw [R,E] at e
  apply mul_left_cancel₀ br
  linear_combination e

theorem actual_j_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < actualMoment m t 1 - actualMoment m t 0 := by
  linarith only [j_actual_link m ht,j_positive m ht]

private theorem h_actual_link (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    54*(2*actualMoment m t 1-actualMoment m t 0-2*actualMoment m t 2) =
      ray (hR m t) (hC m t) (A t ^m) (hS m t) := by
  have br := (b_range ht).1.ne'
  have e := h_identity m t (powerE t m)
  rw [moment_matches,moment_matches,moment_matches] at e
  have R : 27*B t+3*(m:ℝ)*(1-tau t)*(17-48*tau t) = B t*hR m t := by
    unfold hR
    field_simp
  have S : 6*(B t+2*(m:ℝ)*tau t)= B t*hS m t := by
    unfold hS
    field_simp
  have E := radial_eval (hR m t) (hS m t) t (cH m t) (powerE t m)
  have ce : evaluated (cH m t) = hC m t := coeff_eval _ _
  simp only [power_eval,ce] at E
  rw [R,S,E] at e
  apply mul_left_cancel₀ br
  linear_combination e

theorem actual_h_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < 2*actualMoment m t 1-actualMoment m t 0-2*actualMoment m t 2 := by
  linarith only [h_actual_link m ht,h_positive m ht]

/-- All three conditions simultaneously for the true weighted four-source experiment:
two longer rows, two shorter rows, and the marked trial removed from its row. -/
theorem actual_four_moments_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let D1 := actualMoment m t 0
    let D2 := actualMoment m t 1
    let D3 := actualMoment m t 2
    0<D1 ∧ 0<D2-D1 ∧ 0<2*D2-D1-2*D3 :=
  ⟨actual_first_positive m ht,actual_j_positive m ht,actual_h_positive m ht⟩

end Shellsort.JK.ThreePhase
end
