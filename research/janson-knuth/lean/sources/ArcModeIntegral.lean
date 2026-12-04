import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-! Integral over the actual pivot threshold of the folded, square-root
Fourier bound. The two endpoints of [0,1] are both counted. -/
noncomputable section
namespace Shellsort.JK.ArcIntegral
open Set MeasureTheory
open scoped BigOperators

theorem integrated_mode {c : ℝ} (hc : 0<c) :
    (∫ t in (0:ℝ)..1, Real.exp (-4*c*t*(1-t))) ≤ 1/c := by
  let f := fun t : ℝ => Real.exp (-4*c*t*(1-t))
  have cf : Continuous f := by dsimp [f]; fun_prop
  have reflected := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1/2) f 1
  rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at reflected
  have sym : (fun t => f (1-t)) = f := by
    funext t
    dsimp [f]
    congr 1
    ring
  rw [sym] at reflected
  have both := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable 0 (1/2)) (cf.intervalIntegrable (1/2) 1)
  rw [← reflected] at both
  have cg : Continuous (fun t : ℝ => Real.exp ((-2*c)*t)) := by fun_prop
  have half := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/2)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) (fun t ht => by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (mul_nonneg hc.le ht.1)
        (show 0≤1/2-t by linarith [ht.2])])
  have norm := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1/2)
    Real.exp (-2*c)
  simp only [smul_eq_mul,integral_exp,mul_zero,Real.exp_zero] at norm
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  apply (le_div_iff₀ hc).mpr
  nlinarith only [congrArg (fun v : ℝ => v*c) both, mul_le_mul_of_nonneg_right half hc.le,norm,
    Real.exp_pos ((-2*c)*(1/2))]

theorem integral_of_mode_cap {m g A : ℝ} (hm : 0<m) (hg : 0<g) (hA : 0≤A)
    (S : Finset ℕ) (hnz : 0 ∉ S) (f : ℝ → ℝ) (cf : Continuous f)
    (cap : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ A)
    (decay : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ A * ∑ k ∈ S,
      Real.exp (-4*m*(k:ℝ)^2/g^2*t*(1-t))) :
    |∫ t in (0:ℝ)..1, f t| ≤ A * min 1 (Real.pi^2*g^2/(6*m)) := by
  let M := fun (k : ℕ) (t : ℝ) => Real.exp (-4*m*(k:ℝ)^2/g^2*t*(1-t))
  have cm (k) : Continuous (M k) := by dsimp [M]; fun_prop
  have cs : Continuous (fun t => A*∑ k ∈ S, M k t) := by fun_prop
  have pos : (0:ℝ)≤1 := by norm_num
  have absBound : |∫ t in (0:ℝ)..1, f t| ≤ ∫ t in (0:ℝ)..1, |f t| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm pos (f:=f)
  have trivial := intervalIntegral.integral_mono_on (μ:=volume) pos
    (cf.abs.intervalIntegrable _ _) (intervalIntegrable_const (b:=(1:ℝ))) cap
  have main := intervalIntegral.integral_mono_on (μ:=volume) pos
    (cf.abs.intervalIntegrable _ _) (cs.intervalIntegrable _ _) decay
  change _ ≤ ∫ t in (0:ℝ)..1, A*∑ k ∈ S, M k t at main
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => (cm k).intervalIntegrable _ _)] at main
  have each (k : ℕ) (hk : k ∈ S) : (∫ t in (0:ℝ)..1, M k t) ≤
      g^2/m*(1/(k:ℝ)^2) := by
    have hkp : 0 < k := Nat.pos_of_ne_zero (fun e => hnz (e ▸ hk))
    have ck : 0<(k:ℝ) := by exact_mod_cast hkp
    have mode := integrated_mode (c:=m*(k:ℝ)^2/g^2) (by positivity)
    convert mode using 1
    · congr 1; funext t; dsimp [M]; congr 1; ring
    · field_simp
  have bound := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at bound
  have zeta := hasSum_zeta_two.summable.sum_le_tsum S (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at zeta
  rw [mul_min_of_nonneg _ _ hA]
  apply le_min
  · simpa using absBound.trans trivial
  · apply (absBound.trans main).trans
    apply mul_le_mul_of_nonneg_left _ hA
    calc
      _ ≤ _ := bound
      _ ≤ g^2/m*(Real.pi^2/6) := mul_le_mul_of_nonneg_left zeta (by positivity)
      _ = _ := by ring

end Shellsort.JK.ArcIntegral
end
