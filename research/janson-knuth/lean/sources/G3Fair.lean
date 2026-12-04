import G3Test
import JKSign.Smoothing

noncomputable section
namespace Shellsort.JK.G3
open scoped BigOperators

def fairMean (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ Finset.range (n+1), mass n j * f j

private theorem first_mass (n : ℕ) : mass (n+1) 0=(2/3)*mass n 0 := by
  simp [mass,binWeight,pow_succ,div_eq_mul_inv]

private theorem next_mass (n i : ℕ) :
    mass (n+1) (i+1) = (2/3)*mass n (i+1)+(1/3)*mass n i := by
  simp [mass,binWeight,pow_succ,Nat.choose_succ_succ',div_eq_mul_inv]
  ring

private theorem after_last (n : ℕ) : mass n (n+1)=0 := by
  simp [mass,binWeight]

theorem fairMean_step (n : ℕ) (f : ℕ → ℝ) :
    fairMean (n+1) f = fairMean n (trialStep (1/3) f) := by
  have shifted := Finset.sum_range_succ' (fun j => mass n j*f j) (n+1)
  rw [Finset.sum_range_succ,after_last,zero_mul,add_zero] at shifted
  have expand : fairMean (n+1) f =
      (2/3)*((∑ i ∈ Finset.range (n+1), mass n (i+1)*f (i+1))+mass n 0*f 0) +
      (1/3)*(∑ i ∈ Finset.range (n+1), mass n i*f (i+1)) := by
    unfold fairMean
    rw [Finset.sum_range_succ']
    simp_rw [next_mass,add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,first_mass]
    ring
  rw [expand,←shifted]
  unfold fairMean trialStep
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem fairMean_matches_trials (n : ℕ) (f : ℕ → ℝ) :
    fairMean n f = trialExpectation (List.replicate n (1/3)) f := by
  induction n generalizing f with
  | zero => simp [fairMean,mass,binWeight,trialExpectation]
  | succ n ih =>
    rw [fairMean_step,List.replicate_succ,trialExpectation,ih]

theorem absoluteCost_matches_trials (n k z : ℕ) :
    absoluteCost n k z =
      trialExpectation (List.replicate n (1/3)) (fun i => |(i:ℝ)+z-k|) :=
  fairMean_matches_trials n _

theorem absoluteCost_convex (n k z : ℕ) :
    0 ≤ absoluteCost n k z - 2*absoluteCost n k (z+1) + absoluteCost n k (z+2) := by
  unfold absoluteCost
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have norm := abs_add_le ((i:ℝ)+z-k) ((i:ℝ)+((z:ℝ)+2)-k)
  rw [show ((i:ℝ)+z-k)+((i:ℝ)+(z+2)-k)=2*((i:ℝ)+(z+1)-k) by ring,abs_mul] at norm
  norm_num at norm
  have weight : 0 ≤ mass n i := by unfold mass binWeight; positivity
  push_cast
  nlinarith [mul_nonneg weight (show 0≤ |(i:ℝ)+z-k|-2*|(i:ℝ)+(z+1)-k|+
    |(i:ℝ)+(z+2)-k| by linarith)]

end Shellsort.JK.G3
end

#print axioms Shellsort.JK.G3.absoluteCost_matches_trials
#print axioms Shellsort.JK.G3.absoluteCost_convex
