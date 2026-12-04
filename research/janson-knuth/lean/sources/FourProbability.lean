import FourIdentities
import JKSign.Physical

noncomputable section
namespace Shellsort.JK.ThreePhase

def color (s : ℕ) : Fin 3 := ⟨s%3, by omega⟩

/-- The three conditional colour probabilities after independent Bernoulli
trials, started at a specified residue. -/
def residue (t : ℝ) : ℕ → Fin 3 → Fin 3 → ℝ
  | 0,s,j => if s=j then 1 else 0
  | k+1,s,j => (1-t)*residue t k s j+t*residue t k (color (s.val+1)) j

def powerE (t : ℝ) : ℕ → Eisen
  | 0 => ⟨1,0⟩
  | k+1 => mulE (start t) (powerE t k)

theorem power_eval (t : ℝ) (m : ℕ) : evaluated (powerE t m)= A t ^m := by
  induction m with
  | zero => apply Complex.ext <;> simp [powerE,evaluated]
  | succ k ih =>
    rw [powerE,mul_eval,ih,pow_succ']
    congr 1
    change evaluated (start t)=coeff (1-t) t
    apply Complex.ext
    · dsimp [evaluated,coeff,start]; ring
    · dsimp [evaluated,coeff,start]; ring

theorem probability_closed (t : ℝ) (m : ℕ) (s j : Fin 3) :
    residue t m s j = (1+2*rot s.val j.val (powerE t m))/3 := by
  induction m generalizing s with
  | zero =>
    fin_cases s <;> fin_cases j <;> norm_num [residue,powerE,rot]
  | succ k ih =>
    rw [residue,ih,ih,powerE]
    fin_cases s <;> fin_cases j <;> norm_num [color,rot,mulE,start] <;> ring

/-- The recurrence describes the count of successes in the true independent
Bernoulli product, reduced modulo 3. -/
theorem residue_is_product (t : ℝ) (m : ℕ) (s j : Fin 3) :
    residue t m s j = mean (bernoulliVectorWeight t m)
      (fun z => if color (s.val+bitCount z)=j then 1 else 0) := by
  induction m generalizing s with
  | zero =>
    simp [residue,mean,bernoulliVectorWeight,productWeight,bitCount,color,Nat.mod_eq_of_lt s.isLt]
  | succ k ih =>
    rw [residue,ih,ih]
    unfold mean bernoulliVectorWeight productWeight
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,bernoulliWeight]
    simp only [bitCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,ite_false,ite_true,zero_add]
    have shifted (q : ℕ) : color ((color (s.val+1)).val+q) = color (s.val+(1+q)) := by
      apply Fin.ext
      simp only [color]
      omega
    simp_rw [shifted]
    simp only [mul_assoc,←Finset.mul_sum]
    rw [add_comm]
    rfl

def length (m o : ℕ) : ℕ := m+(if o<2 then 1 else 0)

def sourceProbability (m : ℕ) (t : ℝ) (s j : ℕ) :=
  residue t (length m s) (color s) (color j)

def ownerProbability (m : ℕ) (t : ℝ) (s j : ℕ) :=
  residue t (length m s-1) (color s) (color j)

def ownerWeight (m : ℕ) (t : ℝ) (o j : ℕ) : ℝ :=
  (length m o:ℝ)*(ownerProbability m t o j+ownerProbability m t o ((j+2)%3))/2

/-- Source factorial-moment differences with their genuine binomial phases.
An owner is deleted before the three nonowner success probabilities are multiplied. -/
def actualMoment (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ o : Fin 4, ∑ j : Fin 3, ownerWeight m t o j *
    differences k
      (sourceProbability m t (o.succAbove (0:Fin 3)).val j)
      (sourceProbability m t (o.succAbove (1:Fin 3)).val j)
      (sourceProbability m t (o.succAbove (2:Fin 3)).val j)

theorem whole_matches (m : ℕ) (t : ℝ) (s : Fin 4) (j : Fin 3) :
    whole t (powerE t m) s.val j.val = sourceProbability m t s.val j.val := by
  rw [sourceProbability,probability_closed]
  fin_cases s <;> fin_cases j <;> norm_num [whole,length,color,powerE,rot]

theorem previous_rot (t : ℝ) (z : Eisen) (o j : ℕ) :
    rot o j (mulE (conjugate (start t)) (mulE (start t) z)) = B t*rot o j z := by
  unfold rot
  split <;> dsimp [mulE,start,conjugate,B,tau] <;> ring

theorem weight_matches (m : ℕ) (t : ℝ) (o : Fin 4) (j : Fin 3) :
    weightB m t (powerE t m) o.val j.val = B t*ownerWeight m t o.val j.val := by
  have holds (m o j : ℕ) (ho : o<4) (hj : j<3) :
      ((m:ℝ)+(if o<2 then 1 else 0)) * pivotB t (powerE t m) o j =
        B t * (length m o:ℝ) * ownerProbability m t o j := by
    rw [ownerProbability,probability_closed]
    have r (z : Eisen) : rot (color o).val (color j).val z = rot o j z := by
      interval_cases o <;> interval_cases j <;> rfl
    rw [r]
    by_cases hl : o<2
    · simp only [pivotB,hl,↓reduceIte,length,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring
    · cases m with
      | zero => simp [pivotB,hl,length]
      | succ m =>
        simp only [pivotB,hl,↓reduceIte,length,Nat.add_one_sub_one,powerE,Nat.cast_add,Nat.cast_one,add_zero]
        rw [previous_rot]
        ring
  dsimp only [weightB,ownerWeight]
  calc _ = (((m:ℝ)+(if o.val<2 then 1 else 0))*pivotB t (powerE t m) o.val j.val +
        ((m:ℝ)+(if o.val<2 then 1 else 0))*pivotB t (powerE t m) o.val ((j.val+2)%3))/2 := by ring
       _ = _ := by rw [holds m o j o.isLt j.isLt,holds m o _ o.isLt (by omega)]; ring

theorem moment_matches (m : ℕ) (t : ℝ) (k : ℕ) :
    momentB m t (powerE t m) k = B t*actualMoment m t k := by
  unfold momentB actualMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_matches,whole_matches,whole_matches,whole_matches]
  ring

end Shellsort.JK.ThreePhase
end
