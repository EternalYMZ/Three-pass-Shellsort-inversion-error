import ReviewJK.ArcAssembly
import Mathlib.Analysis.Real.Pi.Bounds

/-! The binomial approximation is stated for either order of positive gaps.
Clamping the source length at one keeps the finite estimate valid on empty
short chains as well. -/
noncomputable section
namespace Shellsort.JK.FirstError

def arcScale (n h g : ℕ) : ℝ :=
  min 1 (Real.pi^2 * (g:ℝ)^2 / (6 * (max 1 (n/h) : ℕ)))

theorem arcScale_zero {n h g : ℕ} (m : n/h=0) (hg : 0<g) : arcScale n h g = 1 := by
  have gr : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have g2 : (1:ℝ) ≤ (g:ℝ)^2 := by nlinarith [sq_nonneg ((g:ℝ)-1)]
  have pi : (6:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  unfold arcScale
  rw [m, show max 1 0 = (1:ℕ) by decide, Nat.cast_one, mul_one]
  apply min_eq_left
  apply (le_div_iff₀ (by norm_num : 0<(6:ℝ))).mpr
  nlinarith only [mul_le_mul pi g2 (by norm_num : (0:ℝ)≤1) (sq_nonneg Real.pi)]

theorem all_gap_assembly {n h g : ℕ} (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g)
    (arc : ∀ (i : Fin n) (ell : ℕ), 0<ell → ell<g →
       |observedArc h g ell i-referenceArc h g ell| ≤
         Real.sqrt 3*Real.sqrt ((h-1:ℕ):ℝ)*arcScale n h g) :
    let err := |uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ))-n*psi h g|
    err ≤ n*((g-1:ℕ):ℝ)*(Real.sqrt 3*Real.sqrt ((h-1:ℕ):ℝ)*arcScale n h g)/2 ∧
    err ≤ Real.pi^2/(2*Real.sqrt 3)*(g:ℝ)^3*h*Real.sqrt h := by
  let m := max 1 (n/h)
  have hm : 1≤m := le_max_left _ _
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have nm : (n:ℝ)≤2*(h:ℝ)*m := by
    have low := Nat.lt_mul_div_succ n hh
    have hi : n / h + 1 ≤ 2*m := by have := le_max_right 1 (n/h); omega
    exact_mod_cast (calc
      n ≤ h*(n/h+1) := low.le
      _ ≤ h*(2*m) := Nat.mul_le_mul_left h hi
      _ = 2*h*m := by ring)
  have gs : ((g-1:ℕ):ℝ) ≤ g := by exact_mod_cast Nat.sub_le g 1
  have hs : Real.sqrt ((h-1:ℕ):ℝ) ≤ Real.sqrt h :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le h 1)
  have mix : arcScale n h g ≤ Real.pi^2*(g:ℝ)^2/(6*(m:ℝ)) := min_le_right _ _
  have mix0 : 0 ≤ arcScale n h g := by unfold arcScale; positivity
  have sp : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have coeff : Real.sqrt 3/6 = 1/(2*Real.sqrt 3) := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have first := lastCost_error_of_arc_bound hh hg hc _ arc
  refine ⟨first,first.trans ?_⟩
  calc
    _ ≤ (2*(h:ℝ)*m)*(g:ℝ)*(Real.sqrt 3*Real.sqrt h*
          (Real.pi^2*(g:ℝ)^2/(6*(m:ℝ))))/2 := by gcongr
    _ = (Real.sqrt 3/6)*Real.pi^2*(g:ℝ)^3*h*Real.sqrt h := by field_simp
    _ = _ := by rw [coeff]; ring

end Shellsort.JK.FirstError
end
