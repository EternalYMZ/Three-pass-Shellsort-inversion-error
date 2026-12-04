import FourScalar
import Mathlib.Analysis.Complex.Norm

noncomputable section
namespace Shellsort.JK.ThreePhase
def tau (t : ℝ) := t*(1-t)
def B (t : ℝ) := 1-3*tau t
def u (t : ℝ) := 1-4*tau t
/-- The complex number a + b exp(2πi/3), in real coordinates. -/
def coeff (a b : ℝ) : ℂ := ⟨a-b/2,Real.sqrt 3*b/2⟩
def A (t : ℝ) : ℂ := coeff (1-t) t

theorem tau_range {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) : 0≤tau t ∧ tau t≤1/4 := by
  constructor
  · exact mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  · dsimp [tau]
    nlinarith [sq_nonneg (t-1/2)]

theorem u_range {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) : u t∈Set.Icc (0:ℝ) 1 := by
  have := tau_range ht
  constructor <;> dsimp [u] <;> linarith

theorem b_range {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) : 0<B t ∧ B t≤1 := by
  have := tau_range ht
  constructor <;> dsimp [B] <;> linarith

theorem coeff_sq (a b : ℝ) : ‖coeff a b‖^2 = a^2-a*b+b^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  dsimp [coeff]
  linear_combination b^2/4 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem phase_norm_sq (t : ℝ) (m : ℕ) : ‖A t ^ m‖^2=B t ^m := by
  have single : ‖A t‖^2=B t := by
    rw [A,coeff_sq]
    dsimp [B,tau]
    ring
  rw [norm_pow,←pow_mul,mul_comm m 2,pow_mul,single]

theorem ray_range {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (m : ℕ) :
    0 < ‖A t ^ m‖ ∧ ‖A t ^m‖ ≤ 1 := by
  have ⟨lo,hi⟩ := b_range ht
  have e := phase_norm_sq t m
  constructor
  · have a:=pow_pos lo m
    nlinarith [norm_nonneg (A t ^m)]
  · have a:=pow_le_one₀ lo.le hi (n:=m)
    nlinarith [norm_nonneg (A t ^m)]

/-- Radial, cubic and quartic contributions after Fourier expansion. -/
def ray (R : ℝ) (C y : ℂ) (S : ℝ) : ℝ :=
  R*‖y‖^2+2*(C*y^3).re+S*‖y‖^4

theorem ray_pos {R S : ℝ} {C y : ℂ} (hy : 0<‖y‖) (bound : 2*‖C‖*‖y‖<R) (hS : 0≤S) :
    0<ray R C y S := by
  have re := (abs_le.mp (Complex.abs_re_le_norm (C*y^3))).1
  rw [norm_mul,norm_pow] at re
  have strict := mul_lt_mul_of_pos_right bound (sq_pos_of_pos hy)
  unfold ray
  nlinarith [mul_nonneg hS (pow_nonneg hy.le 4)]

def firstR (m : ℕ) (t : ℝ) := 27*(1+(m:ℝ)*(1-tau t)/B t)
def jR (m : ℕ) (t : ℝ) := 9*(1+3*(m:ℝ)*(1-tau t)*u t/B t)
def jC (m : ℕ) (t : ℝ) := coeff (9*(m:ℝ)*(t-1)+6*t-3) ((9*m+6)*(2*t-1))
def hR (m : ℕ) (t : ℝ) := 27+3*(m:ℝ)*(1-tau t)*(17-48*tau t)/B t
def hC (m : ℕ) (t : ℝ) := coeff (4*(m:ℝ)*(3*t^2-2)+12*t-4) (12*(m+1)*(2*t-1))
def hS (m : ℕ) (t : ℝ) := 6*(1+2*(m:ℝ)*tau t/B t)

theorem first_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < ray (firstR m t) 0 (A t ^m) 0 := by
  have T := tau_range ht
  have br := (b_range ht).1
  have h1 : 0≤1-tau t := by linarith
  apply ray_pos (ray_range ht m).1 _ le_rfl
  simp only [norm_zero,mul_zero,zero_mul]
  unfold firstR
  positivity

theorem j_norm (m : ℕ) (t : ℝ) : 4*‖jC m t‖^2=81*rad m (u t) := by
  rw [jC, coeff_sq]
  dsimp [rad,u,tau]
  ring

theorem j_radial (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    jR m t = 9*lhs m (u t) := by
  have br: B t ≠ 0 := (b_range ht).1.ne'
  have ut:= (u_range ht).1
  have den : 1+3*u t≠0 := by linarith
  unfold jR lhs
  field_simp
  dsimp [u,B,tau]
  ring

theorem j_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < ray (jR m t) (jC m t) (A t ^m) 0 := by
  by_cases zero : m=0
  · subst m
    norm_num [ray,jR,jC,coeff,Complex.mul_re]
    ring_nf
    norm_num
  have ut:=u_range ht
  have U := j_scalar (m:=m) (by omega) ut
  have brow : B t=base (u t) := by dsimp [u,base,B,tau]; ring
  have prod : (2*‖jC m t‖*‖A t ^m‖)^2=81*(base (u t)^m * rad m (u t)) := by
    calc _ = (4*‖jC m t‖^2)*‖A t ^m‖^2 := by ring
         _ = _ := by rw [j_norm,phase_norm_sq,brow]; ring
  have U' : (2*‖jC m t‖*‖A t ^m‖)^2 < (9*lhs m (u t))^2 := by
    rw [prod]
    nlinarith only [U]
  have lo : 0≤9*lhs m (u t) := by
    have un := ut.1
    dsimp [lhs]
    positivity
  apply ray_pos (ray_range ht m).1 _ le_rfl
  rw [j_radial m ht]
  exact (sq_lt_sq₀ (by positivity) lo).mp U'

theorem h_radial (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    27+39*(m:ℝ) ≤ hR m t := by
  have ⟨T,Tm⟩:=tau_range ht
  have br:0<B t := (b_range ht).1
  have b1 : B t≤1-tau t := by dsimp [B]; linarith
  have m0:0≤(m:ℝ) := by positivity
  have ratios : 13*B t ≤ (1-tau t)*(17-48*tau t) := by
    have e : 17-48*tau t = 16*B t+1 := by dsimp [B]; ring
    rw [e]
    nlinarith [mul_nonneg (by linarith : 0≤1-tau t-3/4) br.le]
  dsimp [hR]
  apply add_le_add_right
  apply (le_div_iff₀ br).mpr
  nlinarith [mul_nonneg m0 (sub_nonneg.mpr ratios)]

theorem h_norm (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    2*‖hC m t‖ ≤ 25+31*(m:ℝ) := by
  have ⟨T,Tm⟩:=tau_range ht
  have m0:0≤(m:ℝ) := by positivity
  have re : (hC m t).re=2-(2+12*tau t)*(m:ℝ) := by dsimp [hC,coeff,tau]; ring
  have im : (hC m t).im=6*Real.sqrt 3*(m+1)*(2*t-1) := by dsimp [hC,coeff]; ring
  have absRe : |(hC m t).re|≤2+5*(m:ℝ) := by
    rw [re,abs_le]
    constructor <;> nlinarith [mul_nonneg m0 T, mul_nonneg m0 (sub_nonneg.mpr Tm)]
  have ht' : |2*t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have absIm : |(hC m t).im| ≤ 6*Real.sqrt 3*(m+1) := by
    have pos : 0≤6*Real.sqrt 3*(m+1) := by positivity
    rw [im,abs_mul,abs_of_nonneg pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht' pos
  have s3 : 12*Real.sqrt 3 ≤ 21 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have ab := Complex.norm_le_abs_re_add_abs_im (hC m t)
  nlinarith [mul_nonneg (sub_nonneg.mpr s3) (show (0:ℝ)≤m+1 by positivity)]

theorem h_positive (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < ray (hR m t) (hC m t) (A t ^m) (hS m t) := by
  have br := (b_range ht).1
  have tr := (tau_range ht).1
  have m0 : 0≤(m:ℝ) := by positivity
  have ⟨yp,yub⟩ := ray_range ht m
  have mag := mul_le_mul_of_nonneg_left yub (show 0≤2*‖hC m t‖ by positivity)
  rw [mul_one] at mag
  apply ray_pos yp (mag.trans_lt _) _
  · linarith [h_norm m ht,h_radial m ht]
  · dsimp [hS]
    positivity

end Shellsort.JK.ThreePhase
end
