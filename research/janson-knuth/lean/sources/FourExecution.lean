import FourActual
import TernaryTerminal

noncomputable section
open Finset
open scoped BigOperators
namespace Shellsort.JK.ThreePhase

private def avg {n : ℕ} (p : Fin n→ℝ) (f : ℕ→ℝ) :=
  mean (productWeight (fun j => bernoulliWeight (p j))) (fun z => f (bitCount z))

private theorem avg_zero (p : Fin 0→ℝ) (f : ℕ→ℝ) : avg p f = f 0 := by
  simp [avg,mean,productWeight,bitCount]

private theorem avg_succ {n : ℕ} (p : Fin (n+1)→ℝ) (f : ℕ→ℝ) :
    avg p f = (1-p 0)*avg (fun i=>p i.succ) f + p 0*avg (fun i=>p i.succ) (fun a=>f (1+a)) := by
  have weights (b : Bool) (z : Fin n → Bool) :
      productWeight (fun i => bernoulliWeight (p i)) (Fin.cons b z) =
      bernoulliWeight (p 0) b * productWeight (fun i => bernoulliWeight (p i.succ)) z := by
    simp [productWeight, Fin.prod_univ_succ]
  have count (b : Bool) (z : Fin n → Bool) :
      bitCount (Fin.cons b z) = (if b then 1 else 0)+bitCount z := by
    simp only [bitCount, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  unfold avg mean
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,weights,count,Fintype.sum_bool,
    bernoulliWeight,Bool.false_eq_true,ite_false,ite_true,zero_add]
  simp only [mul_assoc, ←Finset.mul_sum]
  rw [add_comm]

theorem absolute_three (p : Fin 3→ℝ) :
    absoluteCost p 1 = 1-(p 0+p 1+p 2)+2*(p 0*p 1+p 0*p 2+p 1*p 2)-2*p 0*p 1*p 2 := by
  change avg p (fun k => |(k:ℝ)-1|) = _
  simp only [avg_succ,avg_zero]
  norm_num
  ring

theorem reference_four : referenceArc 4 3 1 = 16/27 := by
  rw [referenceArc_eq_binomial_sum]
  norm_num [Finset.sum_range_succ,Nat.choose]

def fourScore (m : ℕ) (t : ℝ) (o : Fin 4) (j : Fin 3) :=
  absoluteCost (fun s : Fin 3 => sourceProbability m t (o.succAbove s).val j.val) 1

theorem length_four (m s : ℕ) : physicalLength (4*m+2) 4 s = length m s := by
  unfold physicalLength sourceTrialLength length
  rw [show (4*m+2)/4=m by omega,show (4*m+2)%4=2 by omega]
  by_cases h:s<2 <;> simp [h]

private theorem color_four (s : ℕ) : color (4*s)=color s := by apply Fin.ext; dsimp [color]; omega

theorem target_four (m : ℕ) (t : ℝ) (o : Fin 4) (j : Fin 3) :
    targetScore (4*m+2) 3 t o j = fourScore m t o j := by
  unfold targetScore fourScore
  congr 1
  funext k
  change residue t (physicalLength (4*m+2) 4 (o.succAbove k).val) (color (4*(o.succAbove k).val)) j =
    sourceProbability m t (o.succAbove k).val j.val
  rw [length_four,color_four,sourceProbability]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm

private theorem cyclic_sum (W : ℝ) (p q : Fin 3→ℝ) :
    W*((∑ j : Fin 3, p j*q (color (j.val+0))) + (∑ j : Fin 3, p j*q (color (j.val+1))))/2 =
      ∑ j : Fin 3, (W*(p j+p (color (j.val+2)))/2)*q j := by
  simp [Fin.sum_univ_succ,color]
  ring

theorem conditional_four (m : ℕ) (t : ℝ) :
    conditionalScore (4*m+2) 3 t =
      ∑ o : Fin 4, ∑ j : Fin 3, ownerWeight m t o.val j.val * fourScore m t o j := by
  unfold conditionalScore
  apply sum_congr rfl
  intro o _
  simp only [markedShift,show (3:ℕ)+1=4 by decide,length_four,color_four,target_four]
  rw [←mul_div_assoc]
  let p (j : Fin 3) := residue t (length m o.val-1) (color o.val) j
  let W : ℝ := length m o.val
  change W*((∑ j : Fin 3, p j*fourScore m t o (color (j.val+0)))+
    (∑ j : Fin 3, p j*fourScore m t o (color (j.val+1))))/2 = _
  rw [cyclic_sum]
  apply sum_congr rfl
  intro j _
  unfold ownerWeight ownerProbability
  simp only [W,p]
  have h0 : color j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have h1 : color ((j.val+2)%3)=color (j.val+2) := by apply Fin.ext; simp [color]
  rw [h0,h1]

theorem residue_total (L : ℕ) (t : ℝ) (s : Fin 3) :
    (∑ j : Fin 3, residue t L s j)=1 := by
  induction L generalizing s with
  | zero => simp [residue]
  | succ l ih =>
    simp only [residue,sum_add_distrib,←Finset.mul_sum,ih]
    ring

theorem four_total (m : ℕ) (t : ℝ) :
    (∑ o : Fin 4, ∑ j : Fin 3, ownerWeight m t o.val j.val) = 4*(m:ℝ)+2 := by
  have each (o : Fin 4) : (∑ j : Fin 3, ownerWeight m t o.val j.val) = length m o.val := by
    let W : ℝ := length m o.val
    let p (j : Fin 3) := residue t (length m o.val-1) (color o.val) j
    have E := cyclic_sum W p (fun _=>1)
    have h0 (j : Fin 3) : color j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have h1 (j : Fin 3) : color ((j.val+2)%3)=color (j.val+2) := by apply Fin.ext; simp [color]
    have w (j : Fin 3) : ownerWeight m t o.val j.val = W*(p j+p (color (j.val+2)))/2 := by
      simp only [ownerWeight,ownerProbability,W,p,h0 j,h1]
    simp only [w]
    simp only [mul_one,p,residue_total] at E
    change _ = W
    linarith
  simp_rw [each]
  norm_num [Fin.sum_univ_succ,length]
  ring

/-- In this physical residue class the signed improvement is exactly the
four-source combination H. All weights in this identity are before division by n. -/
theorem four_conditional_deficit (m : ℕ) (t : ℝ) :
    ((4*m+2:ℕ):ℝ)*referenceArc 4 3 1-conditionalScore (4*m+2) 3 t =
      2*actualMoment m t 1-actualMoment m t 0-2*actualMoment m t 2 := by
  rw [conditional_four,reference_four]
  push_cast
  rw [←four_total m t]
  simp only [actualMoment,sum_mul,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro j _
  unfold fourScore
  rw [absolute_three]
  simp only [differences]
  ring

theorem four_conditional_strict (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    conditionalScore (4*m+2) 3 t < ((4*m+2:ℕ):ℝ)*referenceArc 4 3 1 := by
  have e:=four_conditional_deficit m t
  linarith only [e,actual_h_positive m ht]

/-- Executed ternary second pass, first gap four, no upper limit on n=4m+2. -/
theorem four_three_actual_strict (m : ℕ) :
    uniformAverage (fun p : RankPlacement (4*m+2) =>
      (gapInsertionCost (gapSort (gapSort p 4) 3) 1 (by decide) : ℝ)) <
      ((4*m+2:ℕ):ℝ) * psi 4 3 := by
  apply executed_mean_lt (m:=3) (by decide)
  · exact fun _ ht => (four_conditional_strict m ht).le
  · exact ⟨0,Set.left_mem_Icc.mpr zero_le_one,
      four_conditional_strict m (Set.left_mem_Icc.mpr zero_le_one)⟩

end Shellsort.JK.ThreePhase
end
