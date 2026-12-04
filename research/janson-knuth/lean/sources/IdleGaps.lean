import ShortArrays
import PhysicalCriterion
import Shellsort.FirstPassCostBounds

/-! An actual-cost proof at every length at which both prescribed passes are idle. -/
noncomputable section
namespace Shellsort.JK
open Certified

theorem gapSort_idle {n k : ℕ} (hk : n ≤ k) (p : RankPlacement n) : gapSort p k = p := by
  apply gapSort_unique
  · intro x
    rfl
  · intro x y eq
    rw [Nat.mod_eq_of_lt ((p x).isLt.trans_le hk),
      Nat.mod_eq_of_lt ((p y).isLt.trans_le hk)] at eq
    have same : x=y := p.injective (Fin.ext eq)
    rw [same]
    simp

theorem meanLast_idle {n h g : ℕ} (hh : n ≤ h) (hg : n ≤ g) :
    meanLast n h g = (n:ℝ)*(n-1:ℝ)/4 := by
  unfold meanLast
  simp_rw [gapSort_idle hh, gapSort_idle hg]
  rw [uniform_firstPassCost_quotient_remainder n 1 (by decide)]
  simp [Nat.mod_one]

private theorem small_reference_check : ∀ h g : Fin 16, 2 ≤ h.val → 2 ≤ g.val →
    (min h.val g.val-1) * g.val^(h.val-1) ≤ 2*referenceNumerator h.val g.val := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Uniform reference floor. The reference is defined at noncoprime pairs as well. -/
theorem psi_ge_quarter_min {h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g) :
    (((min h g:ℕ):ℝ)-1)/4 ≤ psi h g := by
  have hr : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have gr : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  let s := Real.sqrt (1+3*((h:ℝ)-1)/2)
  have sp : 0 < s := Real.sqrt_pos.2 (by linarith)
  have sq : s^2=1+3*((h:ℝ)-1)/2 := Real.sq_sqrt (by linarith)
  have l := psi_variance_lower hh hg
  change _ ≤ s*psi h g at l
  have byProduct (x : ℝ) (ineq : (3*s)*(g*(x-1)) ≤ ((h:ℝ)-1)*((g:ℝ)^2-1)) :
      (x-1)/4 ≤ psi h g := by
    apply le_of_mul_le_mul_left (a:=s) _ sp
    apply le_trans _ l
    apply (le_div_iff₀ (by positivity : (0:ℝ)<12*g)).mpr
    linarith only [ineq]
  by_cases big : 16 ≤ h
  · have high : (16:ℝ) ≤ h := by exact_mod_cast big
    have poly := mul_nonneg (sub_nonneg.mpr high) (by linarith : 0 ≤ 2*(h:ℝ)+1)
    have rel : 3*s ≤ (h:ℝ)-1 := (sq_le_sq₀ (by positivity) (by linarith)).mp (by
      nlinarith only [sq,poly])
    have one : g*((g:ℝ)-1) ≤ (g:ℝ)^2-1 := by nlinarith
    have ineq := mul_le_mul rel one
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
    have minle : ((min h g:ℕ):ℝ) ≤ g := by exact_mod_cast min_le_right h g
    exact (byProduct g ineq).trans' (by linarith)
  by_cases wide : 16 ≤ g
  · have hmax : (h:ℝ) ≤ 15 := by exact_mod_cast (show h ≤ 15 by omega)
    have high : (16:ℝ) ≤ g := by exact_mod_cast wide
    have sl : 3*s ≤ 15 := by nlinarith [sq_nonneg (s-5)]
    have base := mul_nonneg (sub_nonneg.mpr high) (by linarith : 0 ≤ (g:ℝ)+1)
    have mid : (3*s)*(g:ℝ) ≤ (g:ℝ)^2-1 :=
      (mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg _)).trans (by nlinarith only [base])
    have mult := mul_le_mul_of_nonneg_left mid (by linarith : 0 ≤ (h:ℝ)-1)
    have minle : ((min h g:ℕ):ℝ) ≤ h := by exact_mod_cast min_le_left h g
    exact (byProduct h (by linarith only [mult])).trans' (by linarith)
  have test := small_reference_check ⟨h,by omega⟩ ⟨g,by omega⟩ hh hg
  change (min h g-1)*g^(h-1) ≤ 2*referenceNumerator h g at test
  have mg : 1 ≤ min h g := le_min (by omega) (by omega)
  have tr : (((min h g:ℕ):ℝ)-1)*(g:ℝ)^(h-1) ≤ 2*(referenceNumerator h g:ℝ) := by
    have casted : ((min h g-1:ℕ):ℝ)*(g:ℝ)^(h-1) ≤ 2*(referenceNumerator h g:ℝ) := by
      exact_mod_cast test
    simpa only [Nat.cast_sub mg,Nat.cast_one] using casted
  have pos : 0 < (g:ℝ)^(h-1) := by positivity
  have ref := (eq_div_iff (ne_of_gt pos)).mp (psi_integer h g (by omega))
  apply le_of_mul_le_mul_right (a:=(g:ℝ)^(h-1)) _ pos
  linarith only [tr,ref]

theorem lastCost_le_psi_idle {n h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g)
    (nsmall : n ≤ min h g) : meanLast n h g ≤ n * psi h g := by
  rw [meanLast_idle (nsmall.trans (min_le_left _ _)) (nsmall.trans (min_le_right _ _))]
  have bound := psi_ge_quarter_min hh hg
  have sz : (n:ℝ) ≤ (min h g:ℕ) := by exact_mod_cast nsmall
  have step := mul_le_mul_of_nonneg_left (show ((n:ℝ)-1)/4 ≤ psi h g by linarith) (Nat.cast_nonneg n (α:=ℝ))
  linarith only [step]

end Shellsort.JK
end
