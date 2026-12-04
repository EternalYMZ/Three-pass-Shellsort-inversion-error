import PhysicalClock
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode
open scoped BigOperators
variable {g : ℕ} [NeZero g]

def heatWeight (h : ℕ) (u : ZMod g) : ℝ :=
  Real.exp (-((g:ℝ)^2/4)*attenuation ((h:ZMod g)*u))

def coordinateWeight (h ell : ℕ) (u : ZMod g) : ℝ :=
  (if u=0 then 1 else ‖hitMode (physicalMask h ell) u‖) * heatWeight h u

def widthTerm (N g ell d : ℕ) : ℝ :=
  |trialExpectation (List.replicate (N-d) ((ell:ℝ)/g)) ((realDifference^[d]) (bill (N+1) g ell))|

/-- Remaining real mass on a word of nonpivot frequencies. -/
def terminalWeight (N g ell : ℕ) [NeZero g] (d : ℕ) (s : ZMod g) : ℝ :=
  if d=0 then 0 else heatWeight (N+1) (-s)*widthTerm N g ell d

/-- Each branch updates just the sum of frequencies modulo g and the number of
nonzero entries. A tabulation needs at most (N+1)^2*g states. -/
def widthRec (N g ell : ℕ) [NeZero g] : ℕ → ℕ → ZMod g → ℝ
  | 0, d, s => terminalWeight N g ell d s
  | m+1, d, s => ∑ u : ZMod g, coordinateWeight (N+1) ell u *
       widthRec N g ell m (d+(if u=0 then 0 else 1)) (s+u)

private theorem widthRec_words (N ell m d : ℕ) (s : ZMod g) :
    widthRec N g ell m d s =
      ∑ v : Fin m → ZMod g, (∏ i,coordinateWeight (N+1) ell (v i)) *
        terminalWeight N g ell (d+activeCount v) (s+∑ i,v i) := by
  induction m generalizing d s with
  | zero => simp [widthRec,activeCount]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ZMod g)).sum_comp]
    simp only [widthRec,Fintype.sum_prod_type, Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,activeCount,ih,Finset.mul_sum,mul_assoc,add_assoc]

private theorem energy_weight {N : ℕ} (k : Frequency N g) :
    Real.exp (-((g:ℝ)^2/4)*frequencyEnergy k) = ∏ i,heatWeight (N+1) (k i) := by
  rw [frequencyEnergy,Finset.mul_sum,Real.exp_sum]
  rfl

omit [NeZero g] in
private theorem activeCount_zero {m : ℕ} (v : Fin m → ZMod g) :
    activeCount v=0 ↔ v=0 := by
  classical
  constructor
  · intro h
    funext i
    by_contra hi
    have bound := Finset.single_le_sum (s:=univ) (f:=fun j : Fin m => if v j=0 then (0:ℕ) else 1)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    change _ ≤ activeCount v at bound
    simp [h] at bound
    exact hi bound
  · rintro rfl
    simp [activeCount]

omit [NeZero g] in
private theorem insert_eq_zero {N : ℕ} (o : Fin (N+1)) (j : ZMod g) (v : Fin N → ZMod g) :
    o.insertNth (α:=fun _ => ZMod g) j v=0 ↔ j=0 ∧ v=0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h o, funext (fun i => by simpa using congrFun h (o.succAbove i))⟩
  · rintro ⟨rfl,rfl⟩
    apply funext
    exact o.succAboveCases (by simp) (by simp)

private theorem word_summand {N : ℕ} (hc : (N+1).Coprime g) (ell : ℕ) (hl : ell≤g)
    (o : Fin (N+1)) (j : ZMod g) (v : Fin N → ZMod g) :
    (if o.insertNth (α:=fun _ => ZMod g) j v=0 then 0 else
      ‖productCoeff (o.insertNth (α:=fun _ => ZMod g) j v) (markedPayoff o (physicalMask (g:=g) (N+1) ell)
        (fun i => (bill (N+1) g ell i : ℂ)))‖ *
        Real.exp (-((g:ℝ)^2/4)*frequencyEnergy (o.insertNth (α:=fun _ => ZMod g) j v))) =
     if j= -(∑ i,v i) then (∏ i,coordinateWeight (N+1) ell (v i)) *
        terminalWeight N g ell (activeCount v) (∑ i,v i) else 0 := by
  have sel := physical_marked_count_fourier (g:=g) (N+1) ell hc hl (o.insertNth (α:=fun _ => ZMod g) j v) o (bill (N+1) g ell)
  dsimp only at sel
  rw [Fin.sum_univ_succAbove _ o] at sel
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at sel
  rw [energy_weight,Fin.prod_univ_succAbove _ o,sel]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,insert_eq_zero]
  by_cases hj : j= -(∑ i,v i)
  · subst j
    by_cases hv : v=0
    · subst v
      simp [terminalWeight,activeCount]
    · simp only [hv,and_false,ite_false,neg_add_cancel,ite_true]
      rw [terminalWeight,ite_eq_right ((activeCount_zero v).not.mpr hv)]
      simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs,coordinateWeight,
        Finset.prod_mul_distrib,widthTerm]
      have per (i : Fin N) :
          ‖(if v i=0 then 1 else hitMode (physicalMask (g:=g) (N+1) ell) (v i) : ℂ)‖ =
            (if v i=0 then (1:ℝ) else ‖hitMode (physicalMask (g:=g) (N+1) ell) (v i)‖) := by
        split <;> simp
      simp_rw [per]
      ring
  · have bad : ¬ j+(∑ i,v i)=0 := by intro e; exact hj (eq_neg_of_add_eq_zero_left e)
    have no : ¬(j=0 ∧ v=0) := by rintro ⟨rfl,rfl⟩; simp at hj
    simp [no,bad,hj]

/-- Exact physical quarter-clock prefactor with the owner coordinate summed
analytically. All owners give one and the same recurrence. -/
theorem ownerConstant_eq_widthRec {N : ℕ} (hc : (N+1).Coprime g) (ell : ℕ)
    (hl : ell≤g) (o : Fin (N+1)) : ownerConstant N g ell o=widthRec N g ell N 0 0 := by
  classical
  rw [widthRec_words]
  simp only [zero_add]
  unfold ownerConstant
  have filterEq : ({0}ᶜ : Finset (Frequency N g))=univ.filter (fun k => k≠0) := by ext k; simp
  rw [filterEq, Finset.sum_filter]
  simp_rw [ite_not]
  rw [← (Fin.insertNthEquiv (fun _ : Fin (N+1) => ZMod g) o).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.insertNthEquiv_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  trans ∑ j : ZMod g, if j= -(∑ i,v i) then (∏ i,coordinateWeight (N+1) ell (v i)) *
        terminalWeight N g ell (activeCount v) (∑ i,v i) else 0
  · exact sum_congr rfl (fun j _ => word_summand hc ell hl o j v)
  · simp


/-- The quarter-clock constant is the average of g-1 dynamic-program values. -/
theorem uniformConstant_eq_widthRec (N g : ℕ) [NeZero g] (hc : (N+1).Coprime g) :
    uniformConstant N g=(∑ ell ∈ (range g).erase 0,widthRec N g ell N 0 0)/(g:ℝ) := by
  unfold uniformConstant
  congr 1
  apply sum_congr rfl
  intro ell hell
  have hl := (mem_range.mp (mem_erase.mp hell).2).le
  have e := funext (ownerConstant_eq_widthRec hc ell hl)
  rw [e]
  simp

end Shellsort.JK.Spectrum
end