import ParityOrder
noncomputable section
namespace Shellsort.JK.Families.Parity
open Finset Shellsort.JK.Certified.Parity
open scoped BigOperators Interval

private theorem five_source_polynomial (x : ℝ) :
    let a : Pair := ((1-x)/2,4)
    let b : Pair := ((1+x)/2,4)
    rawDeleted [a,b,a,b,a] (fun y => |y|) 0=30-12*x^2-2*x^4 := by
  dsimp only
  norm_num [rawDeleted,rawFull,step]
  ring

/-- Aggregate threshold bill for all twenty marked positions. -/
theorem example2052_profile (t : ℝ) :
    (∑ i : Fin 20, physicalArcAtThreshold 4 2 1 i t (fun k => |(k:ℝ)-2|)) =
        15-6*(1-2*t)^8-(1-2*t)^16 := by
  let src (i : Fin 5) : Pair := (black 20 5 i.val t,lengthAt 20 5 i.val)
  have d := all_deleted_means (m:=4) src
  have d2 := physical_arc_sum 20 2 t
  let x := (1-2*t)^4
  let a : Pair := ((1-x)/2,4)
  let b : Pair := ((1+x)/2,4)
  have ls : List.ofFn src=[a,b,a,b,a] := by
    norm_num [List.ofFn_succ,src,a,b,x,black,lengthAt,sourceTrialLength]
  have val := five_source_polynomial x
  change rawDeleted [a,b,a,b,a] (fun y => |y|) 0=_ at val
  rw [ls] at d
  rw [val] at d
  simp only [src] at d
  norm_num only [Nat.cast_ofNat,show (4:ℝ)/2=2 by norm_num] at d
  have sc (y z : ℝ) : y*(2*z)=2*(y*z) := by ring
  simp_rw [sc] at d
  norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat] at d2
  rw [←mul_sum,←d2] at d
  dsimp only [x] at d
  linarith only [d,show ((1-2*t)^4)^2=(1-2*t)^8 by ring,show ((1-2*t)^4)^4=(1-2*t)^16 by ring]

/-- Exact comparison on the executed (5,2,1) permutation, with no numerical
approximation to the twenty-element expectation. -/
theorem example2052 :
    uniformAverage (fun p : RankPlacement 20 =>
      (gapInsertionCost (gapSort (gapSort p 5) 2) 1 (by decide) : ℝ))=364/51 ∧
    (20:ℝ)*psi 5 2=15/2 ∧ deficit 20 5=37/102 := by
  let A (i : Fin 20) (t : ℝ) := physicalArcAtThreshold 4 2 1 i t (fun k => |(k:ℝ)-2|)
  have c (i : Fin 20) : Continuous (A i) := physical_arc_continuous 2 i
  have integrated : (∑ i : Fin 20, observedArc 5 2 1 i) =
      ∫ t in (0:ℝ)..1, ∑ i,A i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (c i).intervalIntegrable 0 1)]
    apply sum_congr rfl
    intro i _
    exact uniform_arc_physical_integral 4 2 1 i (fun k => |(k:ℝ)-2|)
  dsimp only [A] at integrated
  simp_rw [example2052_profile] at integrated
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      show 8=2*4 by decide,ThreeTwo.even_integral,
      show 16=2*8 by decide,ThreeTwo.even_integral] at integrated
  have R : referenceArc 5 2 1=3/4 := by
    rw [referenceArc_eq_binomial_sum]
    norm_num [Finset.sum_range_succ,Nat.choose]
  have widths : (range 2).erase 0={1} := by decide
  have P : (20:ℝ)*psi 5 2=15/2 := by norm_num [psi,widths,R]
  have e := two_mul_lastCost_error (n:=20) (h:=5) (g:=2) (by decide) (by decide) (by decide)
  simp only [widths,sum_singleton,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    R] at e
  norm_num at integrated
  have actual : uniformAverage (fun p : RankPlacement 20 =>
      (gapInsertionCost (gapSort (gapSort p 5) 2) 1 (by decide) : ℝ))=364/51 := by
    norm_num only [Nat.cast_ofNat] at e
    linarith only [P,e,integrated]
  exact ⟨actual,P,by norm_num [deficit,P,actual]⟩

end Shellsort.JK.Families.Parity
end