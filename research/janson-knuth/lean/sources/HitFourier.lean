import ArcDeviation
import CountFourier
import ModeDecay

noncomputable section
namespace Shellsort.JK.FirstError
open Finset ZMod Shellsort.JK.Mode Shellsort.JK.Spectrum
open scoped BigOperators
variable {g : ℕ} [NeZero g]

private theorem hit_inversion (H : ZMod g → Bool) (a : ZMod g) :
    (if H a then (1:ℂ) else 0) = ∑ k, hitMode H k*stdAddChar (a*k) := by
  classical
  have row (x : ZMod g) :
      (∑ k, weight k x * stdAddChar (a*k)) = if x=a then 1 else 0 := by
    have term (k : ZMod g) : weight k x * stdAddChar (a*k) = weight (x-a) k := by
      unfold weight
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [term]
    simp only [weight_sum,sub_eq_zero]
  unfold hitMode
  simp_rw [sum_mul]
  rw [sum_comm]
  have e (x : ZMod g) : (∑ k, (if H x then weight k x else 0)*stdAddChar (a*k)) =
      if H x then (if x=a then 1 else 0) else 0 := by
    cases H x <;> simp [row]
  simp_rw [e]
  by_cases z : H a
  · have v (x : ZMod g) : (if H x then (if x=a then (1:ℂ) else 0) else 0) =
        if x=a then 1 else 0 := by by_cases eq : x=a <;> simp_all
    simp [v,z]
  · have v (x : ZMod g) : (if H x then (if x=a then (1:ℂ) else 0) else 0) = 0 := by
      by_cases eq : x=a <;> simp_all
    simp [v,z]

/-- Every nonzero Fourier coefficient of a zero-one event has norm at most one half.
Center the indicator at one half before using the triangle inequality. -/
theorem hitMode_norm_le_half (H : ZMod g → Bool) (k : ZMod g) (hk : k≠0) :
    ‖hitMode H k‖ ≤ 1/2 := by
  let J (x : ZMod g) : ℂ := if H x then 1 else 0
  have eq : hitMode H k = ∑ x, weight k x*(J x-1/2) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib, ← sum_mul,weight_sum,ite_eq_right hk,zero_mul,sub_zero]
    apply sum_congr rfl
    intro x _
    cases z : H x <;> simp [J,z]
  have rad (x : ZMod g) : ‖J x-1/2‖ = 1/2 := by
    cases z : H x <;> norm_num [J,z,show (1:ℂ)-1/2=1/2 by norm_num]
  have unit (x : ZMod g) : ‖weight k x‖ = (g:ℝ)⁻¹ := by
    simp [weight]
  rw [eq]
  apply (norm_sum_le ..).trans
  simp only [norm_mul,rad,unit,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have gp : (g:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp
  norm_num

def walk (H : ZMod g → Bool) (a : ZMod g) (t : ℝ) (m : ℕ) : ℝ :=
  mean (bernoulliVectorWeight t m) (fun z => if H (a+(bitCount z:ℕ)) then 1 else 0)

private theorem walk_fourier (H : ZMod g → Bool) (a : ZMod g) (t : ℝ) (m : ℕ) :
    (walk H a t m : ℂ) = ∑ k, hitMode H k * stdAddChar (a*k) *
      (1-(t:ℂ)+(t:ℂ)*stdAddChar k)^m := by
  induction m generalizing a with
  | zero =>
    have e : walk H a t 0=(if H a then 1 else 0) := by
      unfold walk
      have h (z : Fin 0 → Bool) : bitCount z=0 := by simp [bitCount]
      simp only [h,Nat.cast_zero,add_zero, mean_const _ (bernoulliVectorWeight_sum t 0)]
    rw [e]
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,pow_zero,mul_one]
    exact hit_inversion H a
  | succ m ih =>
    have step : walk H a t (m+1)=(1-t)*walk H a t m+t*walk H (a+1) t m := by
      unfold walk
      rw [bernoulli_count_succ_mean t m (fun v => if H (a+(v:ZMod g)) then 1 else 0)]
      simp [Nat.cast_add,add_assoc,add_comm]
    rw [step,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,
       Complex.ofReal_one,ih,ih,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [add_mul,one_mul,AddChar.map_add_eq_mul,pow_succ]
    ring

/-- The mass of a cyclic interval is compared to its uniform mass at the true binomial length. -/
theorem walk_fourier_error (H : ZMod g → Bool) (a : ZMod g) (t : ℝ) (m : ℕ) :
    ‖(walk H a t m : ℂ)-hitMode H 0‖ ≤
    (∑ k ∈ (univ : Finset (ZMod g)).erase 0, Real.exp (-(m:ℝ)*t*(1-t)*attenuation k))/2 := by
  let V (k : ZMod g) := hitMode H k * stdAddChar (a*k) * (1-(t:ℂ)+(t:ℂ)*stdAddChar k)^m
  have v0 : V 0 = hitMode H 0 := by simp [V]
  have eq : (walk H a t m : ℂ)-hitMode H 0 = ∑ k ∈ univ.erase 0, V k := by
    rw [walk_fourier]
    change (∑ k,V k)-_=_
    rw [←sum_erase_add _ _ (mem_univ (0:ZMod g)),v0,add_sub_cancel_right]
  rw [eq,Finset.sum_div]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro k hk
  have pow := pow_le_pow_left₀ (norm_nonneg _) (bernoulli_norm_exp t k) m
  rw [← Real.exp_nat_mul] at pow
  simp only [V,norm_mul,character_unit,mul_one,norm_pow]
  rw [div_eq_inv_mul]
  apply mul_le_mul (by simpa using hitMode_norm_le_half H k (mem_erase.mp hk).1)
    (pow.trans_eq ?_) (by positivity) (by positivity)
  congr 1
  ring

end Shellsort.JK.FirstError
end
