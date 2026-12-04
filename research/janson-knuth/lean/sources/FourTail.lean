import FourExecution

noncomputable section
open Finset
open scoped BigOperators
namespace Shellsort.JK.ThreePhase

def testCharge {n : ℕ} (p : Fin n→ℝ) (f : ℕ→ℝ) :=
  mean (productWeight (fun j => bernoulliWeight (p j))) (fun z => f (bitCount z))

private theorem avg_zero (p : Fin 0→ℝ) (f : ℕ→ℝ) : testCharge p f = f 0 := by
  simp [testCharge,mean,productWeight,bitCount]

private theorem avg_succ {n : ℕ} (p : Fin (n+1)→ℝ) (f : ℕ→ℝ) :
    testCharge p f = (1-p 0)*testCharge (fun i=>p i.succ) f + p 0*testCharge (fun i=>p i.succ) (fun a=>f (1+a)) := by
  have weights (b : Bool) (z : Fin n → Bool) :
      productWeight (fun i => bernoulliWeight (p i)) (Fin.cons b z) =
      bernoulliWeight (p 0) b * productWeight (fun i => bernoulliWeight (p i.succ)) z := by
    simp [productWeight, Fin.prod_univ_succ]
  have count (b : Bool) (z : Fin n → Bool) :
      bitCount (Fin.cons b z) = (if b then 1 else 0)+bitCount z := by
    simp only [bitCount, Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  unfold testCharge mean
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,weights,count,Fintype.sum_bool,
    bernoulliWeight,Bool.false_eq_true,ite_false,ite_true,zero_add]
  simp only [mul_assoc, ←Finset.mul_sum]
  rw [add_comm]

def delta1 (f : ℕ→ℝ) : ℝ := f 1-f 0
def delta2 (f : ℕ→ℝ) : ℝ := f 2-2*f 1+f 0
def delta3 (f : ℕ→ℝ) : ℝ := f 3-3*f 2+3*f 1-f 0

theorem three_test_expansion (p : Fin 3→ℝ) (f : ℕ→ℝ) :
    testCharge p f = f 0+delta1 f * (p 0+p 1+p 2) +
      delta2 f*(p 0*p 1+p 0*p 2+p 1*p 2) + delta3 f*p 0*p 1*p 2 := by
  simp only [avg_succ,avg_zero]
  norm_num [delta1,delta2,delta3]
  ring

def fairFourTest (f : ℕ→ℝ) := testCharge (fun _ : Fin 3 => 1/3) f

def actualFourTest (m : ℕ) (t : ℝ) (f : ℕ→ℝ) :=
  ∑ o : Fin 4, ∑ j : Fin 3, ownerWeight m t o.val j.val *
    testCharge (fun s : Fin 3 => sourceProbability m t (o.succAbove s).val j.val) f

/-- Any independent additional Bernoulli rows can be absorbed in f. Only its four
values at 0,1,2,3 are needed for the true weighted residual experiment. -/
theorem four_test_deficit (m : ℕ) (t : ℝ) (f : ℕ→ℝ) :
    (4*(m:ℝ)+2)*fairFourTest f - actualFourTest m t f =
      delta1 f*actualMoment m t 0 + delta2 f*actualMoment m t 1 + delta3 f*actualMoment m t 2 := by
  rw [←four_total m t]
  simp only [actualFourTest,actualMoment,sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro j _
  simp only [fairFourTest,three_test_expansion,differences]
  ring

/-- A cone of four-point test functions simultaneously controlled by all three
strict physical inequalities; includes the boundary case s = 1. -/
theorem four_slopes_strict (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (f : ℕ→ℝ)
    {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) (hb : 0<delta2 f)
    (h3 : delta3 f = -s*delta2 f) (ha : 0 ≤ delta1 f + delta2 f*(1-s/2)) :
    actualFourTest m t f < (4*(m:ℝ)+2)*fairFourTest f := by
  have ⟨hD,hJ,hH⟩ := actual_four_moments_positive m ht
  have e:=four_test_deficit m t f
  rw [h3] at e
  let D := actualMoment m t 0
  let J := actualMoment m t 1-actualMoment m t 0
  let H := 2*actualMoment m t 1-actualMoment m t 0-2*actualMoment m t 2
  change 0<D at hD
  change 0<J at hJ
  change 0<H at hH
  have repr : delta1 f * actualMoment m t 0 + delta2 f * actualMoment m t 1 +
      (-s*delta2 f)*actualMoment m t 2 =
      (s*delta2 f/2)*H+((1-s)*delta2 f)*J+(delta1 f+delta2 f*(1-s/2))*D := by
    dsimp [D,J,H]
    ring
  have last := mul_nonneg ha hD.le
  have mid := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hb.le) hJ.le
  have pos : 0 < (s*delta2 f/2)*H+((1-s)*delta2 f)*J+(delta1 f+delta2 f*(1-s/2))*D := by
    rcases eq_or_lt_of_le hs.1 with eq | st
    · subst s
      simpa only [zero_mul,zero_div,zero_add,sub_zero,one_mul] using
        add_pos_of_pos_of_nonneg (mul_pos hb hJ) last
    · have head := mul_pos (by positivity : 0 < s*delta2 f/2) hH
      linarith
  linarith only [e,repr,pos]

/-- Numerical slope conditions supplied by a shifted fair ternary binomial tail. -/
theorem four_binomial_slopes (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (f : ℕ→ℝ)
    {s : ℝ} (s0 : 0≤s) (s1 : s≤1/3) (hb : 0<delta2 f)
    (h3 : delta3 f = -s*delta2 f) (ha : -(2/3)*delta2 f<delta1 f) :
    actualFourTest m t f < (4*(m:ℝ)+2)*fairFourTest f := by
  apply four_slopes_strict m ht f ⟨s0,by linarith⟩ hb h3
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr s1)]

end Shellsort.JK.ThreePhase
end
