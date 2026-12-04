import PhysicalSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Real ZMod
open scoped BigOperators
variable {n N g : ℕ} [NeZero g]

theorem attenuation_sine (u : ZMod g) :
    attenuation u = 2*(sin ((π/(g:ℝ))*(u.val:ℝ)))^2 := by
  rw [attenuation,stdAddChar_apply,toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  rw [show 2*π*((u.val:ℝ)/g)=2*((π/(g:ℝ))*(u.val:ℝ)) by ring,cos_two_mul_eq_one_sub]
  ring

private theorem first_sine_min (u : ZMod g) (hu : u≠0) :
    sin (π/(g:ℝ)) ≤ sin ((π/(g:ℝ))*(u.val:ℝ)) := by
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  let a := π/(g:ℝ)
  let x := a*(u.val:ℝ)
  have ap : 0≤a := by dsimp [a]; positivity
  have ag : a*(g:ℝ)=π := div_mul_cancel₀ _ gp.ne'
  have low : 1≤u.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero u).not.mpr hu)
  have up : u.val+1≤g := u.val_lt
  have first : a≤x := by
    have q := mul_le_mul_of_nonneg_left (show (1:ℝ)≤u.val by exact_mod_cast low) ap
    simpa [x] using q
  have last : x≤π-a := by
    have q := mul_le_mul_of_nonneg_left (show (u.val:ℝ)+1≤g by exact_mod_cast up) ap
    rw [mul_add,mul_one,ag] at q
    linarith only [q]
  change sin a ≤ sin x
  by_cases h : x≤π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h first
  · rw [←sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem minimum_attenuation (u : ZMod g) (hu : u≠0) :
    2*(sin (π/(g:ℝ)))^2 ≤ attenuation u := by
  have gs : (1:ℝ)≤g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  have gp : 0<(g:ℝ) := by linarith
  have ap : 0≤π/(g:ℝ) := by positivity
  have boundPi : π/(g:ℝ)≤π := (div_le_iff₀ gp).mpr (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr gs)])
  have ss := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ap boundPi) (first_sine_min u hu) 2
  rw [attenuation_sine]
  linarith

omit [NeZero g] in
/-- All 83 compact-endgame rows have g at least 25. The coefficient 194/5
works uniformly for every such integer g, including all larger g. -/
theorem two_frequency_rate (hg : 25≤g) :
    (194:ℝ)/5 ≤ 4*(g:ℝ)^2*sin (π/(g:ℝ))^2 := by
  have gr : (25:ℝ)≤g := by exact_mod_cast hg
  have gp : 0<(g:ℝ) := by linarith
  have gb : 625≤(g:ℝ)^2 := by nlinarith [sq_nonneg ((g:ℝ)-25)]
  have cube : π^3 ≤64 := by norm_num at *; nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 3]
  have error : π^3/(6*(g:ℝ)^2) ≤ (1:ℝ)/50 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have estimate := mul_le_mul_of_nonneg_left (sin_ge_sub_cube (show 0≤π/(g:ℝ) by positivity)) gp.le
  have ident : (g:ℝ)*(π/g-(π/g)^3/6)=π-π^3/(6*(g:ℝ)^2) := by field_simp
  rw [ident] at estimate
  have floor : (78:ℝ)/25 ≤ (g:ℝ)*sin (π/g) := by linarith [pi_gt_d2]
  have sq := pow_le_pow_left₀ (by norm_num : 0≤(78:ℝ)/25) floor 2
  nlinarith only [sq]

theorem exponent_min (i : Fin n) (s : Fin (N+1)) : n/(N+1)-1≤exponent N i s := by
  unfold exponent sourceTrialLength
  split <;> split <;> omega

omit [NeZero g] in
private theorem second_coordinate (k : Frequency N g) (mass : ∑ s,k s=0)
    (nz : k≠0) : ∃ a b, a≠b ∧ k a≠0 ∧ k b≠0 := by
  classical
  have one : ∃ a,k a≠0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨a,ha⟩ := one
  by_contra! none
  have only (b : Fin (N+1)) (hb : b≠a) : k b=0 := none a b (Ne.symm hb) ha
  have eq : ∑ s,k s=k a := sum_eq_single a (fun b _ hb => only b hb) (by simp)
  exact ha (eq.symm.trans mass)

/-- Every nonzero mode which survives rotation has at least two active
physical frequencies after multiplication by the coprime first gap. -/
theorem physical_rate (hg : 25≤g) (hc : (N+1).Coprime g) (i : Fin n)
    (k : Frequency N g) (mass : ∑ s,k s=0) (nz : k≠0) :
    (194:ℝ)/5*((n/(N+1)-1:ℕ):ℝ)/(g:ℝ)^2 ≤ energy i k := by
  classical
  let b : ℝ := (n/(N+1)-1:ℕ)
  let s2 : ℝ := 2*(sin (π/(g:ℝ)))^2
  let term (v : Fin (N+1)) : ℝ := (exponent N i v:ℝ)*attenuation (((N+1:ℕ):ZMod g)*k v)
  have bpos : 0≤b := by dsimp [b]; positivity
  have lo {v : Fin (N+1)} (vne : k v≠0) : b*s2 ≤ term v := by
    have hu := (ZMod.isUnit_iff_coprime (N+1) g).mpr hc
    have nzv : (((N+1:ℕ):ZMod g)*k v)≠0 := fun bad => vne (hu.mul_left_cancel (bad.trans (mul_zero _).symm))
    have bv : b≤exponent N i v := by dsimp [b]; exact_mod_cast exponent_min i v
    exact mul_le_mul bv (minimum_attenuation _ nzv) (by dsimp [s2]; positivity) (Nat.cast_nonneg _)
  obtain ⟨a,d,h,h1,h2⟩ := second_coordinate k mass nz
  have small : (∑ v ∈ ({a,d}:Finset (Fin (N+1))), term v) ≤ ∑ v, term v := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    exact mul_nonneg (Nat.cast_nonneg _) (attenuation_nonneg _)
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr h),Finset.sum_singleton] at small
  have s : b*(2*s2)≤energy i k := by
    change b*(2*s2)≤∑ v,term v
    linarith [lo h1,lo h2]
  apply le_trans _ s
  have gpositive : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  apply (div_le_iff₀ (by positivity)).mpr
  have rate := mul_le_mul_of_nonneg_right (two_frequency_rate hg) bpos
  change (194:ℝ)/5*b ≤ b*(2*(2*(sin (π/(g:ℝ)))^2))*(g:ℝ)^2
  nlinarith only [rate]

end Shellsort.JK.Spectrum
end
