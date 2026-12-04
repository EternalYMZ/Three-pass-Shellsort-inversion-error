import Shellsort.F09SecondBinomial
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Shellsort.F09.FourPass
open Shellsort.F09Second

private theorem square_wallis (m : ℕ) :
    (integratedDifference m)^2 * (2*m+1) = (m:ℝ)^2*Real.Wallis.W m/4 := by
  have fac : (m.centralBinom:ℝ)*(m.factorial:ℝ)^2 = (2*m).factorial := by
    exact_mod_cast (show m.centralBinom*m.factorial^2 = (2*m).factorial by
      simpa [Nat.centralBinom_eq_two_mul_choose, two_mul, pow_two, mul_assoc] using
        Nat.add_choose_mul_factorial_mul_factorial m m)
  have cb : (0:ℝ) < m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
  have powers : (2:ℝ)^(4*m) = (4^m:ℝ)^2 := by
    calc (2:ℝ)^(4*m) = (2^4:ℝ)^m := pow_mul _ _ _
         _ = (4^2:ℝ)^m := by norm_num
         _ = (4^m:ℝ)^2 := by
           simpa only [pow_mul] using congrArg (fun k : ℕ => (4:ℝ)^k) (Nat.mul_comm 2 m)
  rw [integratedDifference_exact, Real.Wallis.W_eq_factorial_ratio, ← fac, powers]
  field_simp
  ring

/-- Wallis' two finite inequalities leave an absolute error at most one, uniformly in m. -/
theorem integrated_error (m : ℕ) :
    let a := Real.sqrt Real.pi/4*Real.sqrt m
    integratedDifference m ≤ a ∧ a ≤ integratedDifference m+1 := by
  let D := integratedDifference m
  let a := Real.sqrt Real.pi/4*Real.sqrt m
  have dn : 0≤D := by dsimp [D]; rw [integratedDifference_exact]; positivity
  have an : 0≤a := by dsimp [a]; positivity
  have qa : a^2=Real.pi*m/16 := by
    dsimp [a]
    rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]
    ring
  have sq := square_wallis m
  change D^2*(2*(m:ℝ)+1) = _ at sq
  have hi := mul_le_mul_of_nonneg_left (Real.Wallis.W_le m) (sq_nonneg (m:ℝ))
  have upper : D^2≤a^2 := by
    rw [qa]
    apply le_of_mul_le_mul_right (a:=2*(m:ℝ)+1) _ (by positivity)
    nlinarith only [sq,hi,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m)]
  have lo := Real.Wallis.le_W m
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at lo
  have multi := mul_le_mul_of_nonneg_left lo (sq_nonneg (m:ℝ))
  have low : Real.pi*((m:ℝ)-1)/16 ≤ D^2 := by
    apply le_of_mul_le_mul_right (a:=(2*(m:ℝ)+1)*(2*m+2)) _ (by positivity)
    nlinarith only [sq, multi, congrArg (fun x : ℝ => x*(2*m+2)) sq,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m),Real.pi_pos]
  have da := (sq_le_sq₀ dn an).mp upper
  change D≤a ∧ a≤D+1
  refine ⟨da, ?_⟩
  nlinarith only [qa, low, Real.pi_lt_four, sq_nonneg (a-D-1),
    mul_nonneg dn (sub_nonneg.mpr da)]

end Shellsort.F09.FourPass
end
