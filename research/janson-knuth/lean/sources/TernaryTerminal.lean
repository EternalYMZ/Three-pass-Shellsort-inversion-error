import TernaryOwners

noncomputable section
open Finset
open scoped BigOperators Interval
namespace Shellsort.JK.ThreePhase

def width {n : ℕ} (m ell : ℕ) (i : Fin n) (t : ℝ) :=
  physicalArcAtThreshold m 3 ell i t (fun k => |(k:ℝ)-(((m+1)*ell/3:ℕ):ℝ)|)

theorem width_continuous {n : ℕ} (m ell : ℕ) (i : Fin n) : Continuous (width m ell i) := by
  unfold width
  simp_rw [← physicalArc_threshold_law]
  unfold mean bernoulliVectorWeight
  simp_rw [bernoulli_product_weight_eq]
  fun_prop

theorem conditional_continuous {n m : ℕ} (hc : Nat.Coprime (m+1) 3) :
    Continuous (conditionalScore n m) := by
  have c1 (i : Fin n) := width_continuous m 1 i
  have c2 (i : Fin n) := width_continuous m 2 i
  have ce : Continuous (fun t : ℝ => (∑ i : Fin n, (width m 1 i t+width m 2 i t))/2) :=
    (continuous_finsetSum _ (fun i _ => (c1 i).add (c2 i))).div_const 2
  have eqfun : conditionalScore n m = fun t => (∑ i : Fin n, (width m 1 i t+width m 2 i t))/2 := by
    funext t
    have e:= executed_widths (n:=n) hc t
    change (∑ i : Fin n, (width m 1 i t+width m 2 i t)) = 2*conditionalScore n m t at e
    linarith
  rwa [eqfun]

private theorem widths_sum (f : ℕ→ℝ) :
    (∑ ell ∈ (range 3).erase 0, f ell) = f 1+f 2 := by
  have widths : (range 3).erase 0=insert 1 ({2}:Finset ℕ) := by decide
  rw [widths, sum_insert (show (1:ℕ)∉({2}:Finset ℕ) by decide), sum_singleton]

theorem ternary_psi {m : ℕ} (hc : Nat.Coprime (m+1) 3) :
    psi (m+1) 3=referenceArc (m+1) 3 1 := by
  unfold psi
  rw [widths_sum,reference_width_two hc]
  ring

/-- Exact uniform-permutation terminal cost for every coprime first gap and second
gap three, expressed by a three-colour average with its true owner and row lengths. -/
theorem executed_mean_eq_integral {n m : ℕ} (hc : Nat.Coprime (m+1) 3) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (m+1)) 3) 1 (by decide) : ℝ)) =
      ∫ t : ℝ in 0..1, conditionalScore n m t := by
  have o (ell : ℕ) (i : Fin n) : observedArc (m+1) 3 ell i = ∫ t : ℝ in 0..1, width m ell i t := by
    unfold observedArc width
    exact uniform_arc_physical_integral m 3 ell i (fun k => |(k:ℝ)-(((m+1)*ell/3:ℕ):ℝ)|)
  have integrated : (∑ i : Fin n, (observedArc (m+1) 3 1 i + observedArc (m+1) 3 2 i)) =
      2 * ∫ t : ℝ in 0..1, conditionalScore n m t := by
    rw [← intervalIntegral.integral_const_mul]
    calc _ = ∫ t : ℝ in 0..1, ∑ i : Fin n, (width m 1 i t+width m 2 i t) := by
          rw [intervalIntegral.integral_finsetSum (f:=fun i t => width m 1 i t+width m 2 i t) (fun i _ =>
            ((width_continuous m 1 i).add (width_continuous m 2 i)).intervalIntegrable 0 1)]
          apply sum_congr rfl
          intro i _
          simp only [o,intervalIntegral.integral_add ((width_continuous m 1 i).intervalIntegrable 0 1)
            ((width_continuous m 2 i).intervalIntegrable 0 1)]
         _ = _ := by
          apply intervalIntegral.integral_congr
          intro t _
          exact executed_widths hc t
  have e:=two_mul_lastCost_error (n:=n) (h:=m+1) (g:=3) (by omega) (by decide) hc
  simp only [widths_sum,reference_width_two hc,ternary_psi hc] at e
  simp_rw [show ∀ a b q : ℝ, a-q+(b-q) = a+b-2*q by intros;ring] at e
  rw [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,integrated] at e
  linarith

/-- A simultaneous three-colour comparison suffices; strictness at any one
threshold, including an endpoint, yields strictness for the uniform mean. -/
theorem executed_mean_lt {n m : ℕ} (hc : Nat.Coprime (m+1) 3)
    (hle : ∀ t∈Set.Icc (0:ℝ) 1, conditionalScore n m t ≤ n*referenceArc (m+1) 3 1)
    (hlt : ∃ t∈Set.Icc (0:ℝ) 1, conditionalScore n m t < n*referenceArc (m+1) 3 1) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (m+1)) 3) 1 (by decide) : ℝ)) <
      n*psi (m+1) 3 := by
  rw [executed_mean_eq_integral hc,ternary_psi hc]
  have E := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=conditionalScore n m) (g:=fun _ => (n:ℝ)*referenceArc (m+1) 3 1) (a:=0) (b:=1)
    zero_lt_one (conditional_continuous hc).continuousOn continuousOn_const
    (fun t h => hle t ⟨h.1.le,h.2⟩) hlt
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using E

end Shellsort.JK.ThreePhase
end
