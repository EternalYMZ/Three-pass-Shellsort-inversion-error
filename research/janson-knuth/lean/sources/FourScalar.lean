import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Shellsort.JK.ThreePhase
def base (u : ℝ) : ℝ := (1+3*u)/4
def lhs (m : ℕ) (u : ℝ) : ℝ := 1 + 3*(m:ℝ)*u*(3+u)/(1+3*u)
def rad (m : ℕ) (u : ℝ) : ℝ := (m:ℝ)^2 + 3*((m:ℝ)+2/3)^2*u

theorem small_scalar {m : ℕ} (hm : m=1 ∨ m=2) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    base u ^m * rad m u < lhs m u ^2 := by
  have lo := hu.1
  have hi := hu.2
  have up4 := pow_le_pow_of_le_one lo hi (show 2≤4 by decide)
  have up5 := pow_le_pow_of_le_one lo hi (show 2≤5 by decide)
  have den : 0 < 1+3*u := by linarith
  rcases hm with rfl | rfl
  · have ident : 3*4*(1+3*u)^2*(lhs 1 u^2-base u^1 * rad 1 u)
        = 9+236*u+1494*u^2+108*u^3-567*u^4 := by
      unfold lhs base rad
      norm_num
      field_simp
      ring
    have pos : 0 < 9+236*u+1494*u^2+108*u^3-567*u^4 := by
      nlinarith [sq_nonneg u, pow_nonneg lo 3]
    exact sub_pos.mp (pos_of_mul_pos_right (ident.symm ▸ pos) (by positivity))
  · have ident : 3*4^2*(1+3*u)^2*(lhs 2 u^2-base u^2 * rad 2 u)
        = 36+1808*u+20328*u^2+7344*u^3-6156*u^4-5184*u^5 := by
      unfold lhs base rad
      norm_num
      field_simp
      ring
    have pos : 0 < 36+1808*u+20328*u^2+7344*u^3-6156*u^4-5184*u^5 := by
      nlinarith [sq_nonneg u, pow_nonneg lo 3]
    exact sub_pos.mp (pos_of_mul_pos_right (ident.symm ▸ pos) (by positivity))

theorem dyadic_decay {m : ℕ} (hm : 3≤m) : (2*(m:ℝ)+4/3)/2^m ≤ 11/12 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e := (div_le_iff₀ (by positivity : (0:ℝ)<2^k)).mp ih
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(k+1))).mpr
    have hk' : 3≤(k:ℝ) := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem chord {m : ℕ} (hm : 3≤m) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    base u ^ ((m:ℝ)/2) ≤ (1-u)/2^m+u := by
  have lo:=hu.1
  have hi:=hu.2
  have he : 1 ≤ (m:ℝ)/2 := by
    have : 3≤(m:ℝ) := by exact_mod_cast hm
    linarith
  have v := (convexOn_rpow he).2 (show (1/4:ℝ)∈Set.Ici 0 by norm_num)
    (show (1:ℝ)∈Set.Ici 0 by norm_num) (show 0≤1-u by linarith) lo (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at v
  have ev : (1/4:ℝ)^((m:ℝ)/2)= 1/2^m := by
    rw [show (1/4:ℝ) = (1/2:ℝ)^(2:ℝ) by norm_num,←Real.rpow_mul (by norm_num)]
    rw [show 2*((m:ℝ)/2)=(m:ℝ) by ring, Real.rpow_natCast, div_pow,one_pow]
  rw [ev] at v
  calc base u ^ ((m:ℝ)/2) = ((1-u)*(1/4)+u)^((m:ℝ)/2) := by
          congr 1
          dsimp [base]
          ring
       _ ≤ (1-u)*(1/2^m)+u := v
       _ = _ := by ring

theorem large_scalar {m : ℕ} (hm : 3≤m) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    base u^m * rad m u < lhs m u ^2 := by
  have lo:=hu.1
  have hi:=hu.2
  have mr : 3≤(m:ℝ) := by exact_mod_cast hm
  have a : 0≤(m:ℝ) := by positivity
  have den : 0<1+3*u := by linarith
  have basepos : 0 < base u := by dsimp [base]; linarith
  let x := base u ^ ((m:ℝ)/2)
  let M := 2*(m:ℝ)+4/3
  have x0 : 0≤x := Real.rpow_nonneg basepos.le _
  have M0 : 0≤M := by dsimp [M]; positivity
  have x2 : x^2=base u^m := by
    change (base u ^ ((m:ℝ)/2))^2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul basepos.le]
    norm_num
  have rad_bound : rad m u ≤ M^2 := by
    have b := mul_le_mul_of_nonneg_left hi (sq_nonneg ((m:ℝ)+2/3))
    dsimp [rad,M]
    nlinarith
  have lhs_bound : 1+3*(m:ℝ)*u ≤ lhs m u := by
    dsimp [lhs]
    apply add_le_add_right
    apply (le_div_iff₀ den).mpr
    nlinarith [mul_nonneg (mul_nonneg a lo) (sub_nonneg.mpr hi)]
  have xbound := mul_le_mul_of_nonneg_right (chord hm hu) M0
  have d : M/2^m ≤ 11/12 := dyadic_decay hm
  have d' := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hi)
  have ex : ((1-u)/2^m+u)*M = (1-u)*(M/2^m)+u*M := by ring
  rw [ex] at xbound
  have Mbound : M ≤ 3*(m:ℝ) := by dsimp [M]; linarith
  have mx : x*M < lhs m u := by
    apply lt_of_lt_of_le _ lhs_bound
    have e := mul_le_mul_of_nonneg_left Mbound lo
    change x * M ≤ _ at xbound
    linarith
  have bound := mul_le_mul_of_nonneg_left rad_bound (sq_nonneg x)
  rw [←x2]
  calc x^2*rad m u ≤ x^2*M^2 := bound
       _ = (x*M)^2 := by ring
       _ < lhs m u ^2 := (sq_lt_sq₀ (mul_nonneg x0 M0) ((mul_nonneg x0 M0).trans mx.le)).mpr mx

theorem j_scalar {m : ℕ} (hm : 0<m) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    base u ^m * rad m u < lhs m u ^2 := by
  by_cases h : m=1 ∨ m=2
  · exact small_scalar h hu
  · exact large_scalar (by omega) hu

end Shellsort.JK.ThreePhase
end
