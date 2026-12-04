import Shellsort.F09PhaseVisitMoments
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

/-- Mass at the residue j of the difference of two independent Bin(m,t) counts. -/
def cyclicDifferenceMass (g m : ℕ) (t : ℝ) (j : ℤ) : ℝ :=
  binomialDifferenceMean m t (fun z => if (⌊z⌋ : ZMod g)=(j : ZMod g) then 1 else 0)

private theorem mass_zero (g : ℕ) (t : ℝ) (j : ℤ) :
    cyclicDifferenceMass g 0 t j = if (j:ZMod g)=0 then 1 else 0 := by
  by_cases z : (j:ZMod g)=0 <;> simp [cyclicDifferenceMass,binomialDifferenceMean,bitCount,mean_const _ (bernoulliVectorWeight_sum t 0),z,Ne.symm]

theorem cyclicDifferenceMass_step (g m : ℕ) (t : ℝ) (j : ℤ) :
    let a := t*(1-t)
    cyclicDifferenceMass g (m+1) t j = (1-2*a)*cyclicDifferenceMass g m t j+
      a*cyclicDifferenceMass g m t (j-1)+a*cyclicDifferenceMass g m t (j+1) := by
  unfold cyclicDifferenceMass
  rw [binomialDifferenceMean_succ]
  let w (i : ℤ) (z : ℝ) : ℝ := if (⌊z⌋:ZMod g)=(i:ZMod g) then 1 else 0
  have lo (z : ℝ) : w j (z-1)=w (j+1) z := by
    unfold w
    rw [Int.floor_sub_one]
    push_cast
    simp [sub_eq_iff_eq_add]
  have hi (z : ℝ) : w j (z+1)=w (j-1) z := by
    unfold w
    rw [Int.floor_add_one]
    push_cast
    simp [eq_sub_iff_add_eq]
  change binomialDifferenceMean m t (fun z => (1-t)*((1-t)*w j z+t*w j (z-1))+
    t*((1-t)*w j (z+1)+t*w j z)) = _
  simp only [lo,hi,binomialDifferenceMean,mean_add,phaseMean_scale]
  change _=(1-2*(t*(1-t)))*binomialDifferenceMean m t (w j)+
    (t*(1-t))*binomialDifferenceMean m t (w (j-1))+(t*(1-t))*binomialDifferenceMean m t (w (j+1))
  dsimp only [binomialDifferenceMean]
  ring

theorem cyclicDifferenceMass_period (g m : ℕ) (t : ℝ) (j : ℤ) :
    cyclicDifferenceMass g m t (j+g) = cyclicDifferenceMass g m t j := by
  simp [cyclicDifferenceMass]

theorem cyclicDifferenceMass_neg (g m : ℕ) (t : ℝ) (j : ℤ) :
    cyclicDifferenceMass g m t (-j) = cyclicDifferenceMass g m t j := by
  induction m generalizing j with
  | zero => simp only [mass_zero,Int.cast_neg,neg_eq_zero]
  | succ m ih =>
    rw [cyclicDifferenceMass_step,cyclicDifferenceMass_step]
    rw [show -j-1= -(j+1) by ring,show -j+1= -(j-1) by ring,ih,ih,ih]
    ring

/-- Along either half-circle the difference mass decreases with the distance
from zero, even at the antipode and for the two-point circle. -/
theorem cyclicDifferenceMass_antitone {g : ℕ} (_hg : 0<g) (m : ℕ) (t : ℝ)
    (ht : t∈Set.Icc 0 1) {j : ℤ} (hj : 0≤j) (upper : 2*j+2≤(g:ℤ)) :
    cyclicDifferenceMass g m t (j+1) ≤ cyclicDifferenceMass g m t j := by
  induction m generalizing j with
  | zero =>
    simp only [mass_zero]
    have non : ((j+1:ℤ):ZMod g)≠0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro d
      exact (not_le_of_gt (show j+1<(g:ℤ) by omega)) (Int.le_of_dvd (by omega) d)
    simp only [non,ite_false]; split <;> norm_num
  | succ m ih =>
    let f := cyclicDifferenceMass g m t
    let d := fun i : ℤ => f i-f (i+1)
    let a := t*(1-t)
    have a0 : 0≤a := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have a4 : 4*a≤1 := by dsimp [a]; nlinarith only [sq_nonneg (2*t-1)]
    have dj : 0≤d j := sub_nonneg.mpr (ih hj upper)
    have left : -d j ≤ d (j-1) := by
      by_cases z : j=0
      · subst j
        have e := cyclicDifferenceMass_neg g m t 1
        change -(f 0-f 1) ≤ f (-1)-f 0
        change f (-1)=f 1 at e
        linarith
      · have e := ih (j:=j-1) (by omega) (by omega)
        change -d j ≤ f (j-1)-f (j-1+1)
        linarith only [dj,e]
    have right : -d j ≤ d (j+1) := by
      by_cases inner : 2*(j+1)+2≤(g:ℤ)
      · have e := ih (j:=j+1) (by omega) inner
        exact (neg_nonpos.mpr dj).trans (sub_nonneg.mpr e)
      · have congr (i : ℤ) : f ((g:ℤ)-i) = f i := by
          calc f ((g:ℤ)-i) = f (-i+g) := by congr 1; ring
               _ = f (-i) := cyclicDifferenceMass_period g m t (-i)
               _ = f i := cyclicDifferenceMass_neg g m t i
        have disj : (g:ℤ)=2*j+2 ∨ (g:ℤ)=2*j+3 := by omega
        rcases disj with e|e
        · have r := congr j
          rw [show (g:ℤ)-j=j+1+1 by omega] at r
          dsimp [d]; linarith only [r]
        · have r := congr (j+1)
          rw [show (g:ℤ)-(j+1)=j+1+1 by omega] at r
          dsimp [d] at *; linarith only [r,dj]
    have main := mul_nonneg (show 0≤1-4*a by linarith) dj
    have edge₁ := mul_le_mul_of_nonneg_left left a0
    have edge₂ := mul_le_mul_of_nonneg_left right a0
    rw [cyclicDifferenceMass_step,cyclicDifferenceMass_step]
    change (1-2*a)*f (j+1)+a*f (j+1-1)+a*f (j+1+1) ≤ (1-2*a)*f j+a*f (j-1)+a*f (j+1)
    dsimp only [d] at main edge₁ edge₂
    simp only [add_sub_cancel_right,sub_add_cancel] at *
    linarith only [main,edge₁,edge₂]

theorem cyclicDifferenceMass_nonneg (g m : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) (j : ℤ) :
    0≤cyclicDifferenceMass g m t j := by
  unfold cyclicDifferenceMass binomialDifferenceMean mean
  apply sum_nonneg
  intro x _
  apply mul_nonneg (bernoulliVectorWeight_nonneg t ht m x) (sum_nonneg _)
  intro y _
  apply mul_nonneg (bernoulliVectorWeight_nonneg t ht m y)
  dsimp only; split <;> norm_num

theorem cyclicDifferenceMass_sum {g : ℕ} (hg : 0<g) (m : ℕ) (t : ℝ) :
    ∑ i ∈ range g, cyclicDifferenceMass g m t i = 1 := by
  let _ : NeZero g := ⟨hg.ne'⟩
  let w := bernoulliVectorWeight t m
  have unit (z : ℝ) : (∑ i ∈ range g, if (⌊z⌋:ZMod g)=(i:ZMod g) then (1:ℝ) else 0)=1 := by
    let q : ZMod g := ⌊z⌋
    have rep (i : ℕ) (hi : i∈range g) : (q=(i:ZMod g)) ↔ q.val=i := by
      constructor
      · intro e; simp only [e,ZMod.val_natCast_of_lt (mem_range.mp hi)] 
      · intro e; rw [←e,ZMod.natCast_zmod_val]
    change (∑ i ∈ range g, if q=(i:ZMod g) then (1:ℝ) else 0)=1
    calc _ = ∑ i ∈ range g, if q.val=i then (1:ℝ) else 0 := sum_congr rfl (fun i hi => if_congr (rep i hi) rfl rfl)
         _ = 1 := by simp [mem_range.mpr q.val_lt]
  unfold cyclicDifferenceMass binomialDifferenceMean
  rw [←prefix_mean_finset_sum]
  simp_rw [←prefix_mean_finset_sum,Int.cast_natCast,unit,mean_const _ (bernoulliVectorWeight_sum t m)]

/-- Every point at cyclic distance at least r from zero has mass at most
1/(r+1), uniformly in the time, threshold, and circle size. -/
theorem cyclicDifferenceMass_far {g : ℕ} (hg : 0<g) (m : ℕ) (t : ℝ)
    (ht : t∈Set.Icc 0 1) {j r : ℕ} (hr : r≤j) (hj : j+r≤g) :
    cyclicDifferenceMass g m t j ≤ 1/((r:ℝ)+1) := by
  let a := min j (g-j)
  have ra : r≤a := Nat.le_min.mpr ⟨hr,by omega⟩
  have half : 2*a≤g := by dsimp [a]; omega
  have reflected : cyclicDifferenceMass g m t (a:ℤ)=cyclicDifferenceMass g m t j := by
    by_cases first : j≤g-j
    · simp [a,first]
    rw [show a=g-j by exact min_eq_right (by omega),Nat.cast_sub (by omega : j≤g)]
    rw [show (g:ℤ)-j= -(j:ℤ)+g by ring,cyclicDifferenceMass_period,cyclicDifferenceMass_neg]
  have decreasing (u d : ℕ) (le : 2*(u+d)≤g) :
      cyclicDifferenceMass g m t ((u+d:ℕ):ℤ) ≤ cyclicDifferenceMass g m t u := by
    induction d with
    | zero => simp
    | succ d ih =>
      have step := cyclicDifferenceMass_antitone hg m t ht (j:=((u+d:ℕ):ℤ)) (by positivity) (by omega)
      exact_mod_cast step.trans (ih (by omega))
  have each (i : ℕ) (hi : i∈range (r+1)) : cyclicDifferenceMass g m t j ≤ cyclicDifferenceMass g m t i := by
    rw [←reflected]
    have e := decreasing i (a-i) (by have := mem_range.mp hi; omega)
    exact (by simpa only [Nat.add_sub_of_le (by have := mem_range.mp hi; omega : i≤a)] using e)
  have point := sum_le_sum each
  have cap := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => cyclicDifferenceMass g m t i)
    (range_mono (show r+1≤g by omega)) (fun i _ _ => cyclicDifferenceMass_nonneg _ _ _ ht _)
  rw [cyclicDifferenceMass_sum hg m t] at cap
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at point
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [point,cap]

end Shellsort.JK
