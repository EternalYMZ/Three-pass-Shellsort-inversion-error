import CrossFloor
import Shellsort.F09ArcAveraging
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset MeasureTheory
open scoped BigOperators

/-- The inverse square-root singularity is integrable at both true pivot
endpoints. The elementary dominating pair has total integral four. -/
theorem integrated_threshold {f : ℝ → ℝ} {C : ℝ} (c0 : 0≤C)
    (hf : IntervalIntegrable f volume 0 1)
    (bound : ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ≤ C/sqrt (v t)) :
    (∫ t : ℝ in 0..1, f t) ≤ 4*C := by
  let P := fun t : ℝ => t^(-(1/2:ℝ))
  have hp : IntervalIntegrable P volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hq : IntervalIntegrable (fun t => P (1-t)) volume 0 1 := by simpa using (hp.comp_sub_left 1).symm
  have intP : (∫ t : ℝ in 0..1, P t)=2 := by
    dsimp [P]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have intQ : (∫ t : ℝ in 0..1,P (1-t))=2 := by simpa using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) P 1).trans (by simpa using intP)
  have H := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf ((hp.add hq).const_mul C) (fun t ht => by
    apply (bound t ht).trans
    have u : 0<1-t := sub_pos.mpr ht.2
    have tp := sqrt_pos.mpr ht.1
    have up := sqrt_pos.mpr u
    have eq (x : ℝ) (h : 0≤x) : P x = 1/sqrt x := by simp [P,Real.rpow_neg h,Real.sqrt_eq_rpow,one_div]
    change C/sqrt (v t) ≤ C*(P t+P (1-t))
    rw [eq _ ht.1.le,eq _ u.le,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ c0
    rw [v,sqrt_mul ht.1.le]
    have xlo : t≤sqrt t := (le_sqrt ht.1.le ht.1.le).mpr (by nlinarith [mul_nonneg ht.1.le u.le])
    have ylo : 1-t≤sqrt (1-t) := (le_sqrt u.le u.le).mpr (by nlinarith [mul_nonneg ht.1.le u.le])
    field_simp
    linarith only [xlo,ylo])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hp hq,intP,intQ] at H
  linarith

private theorem event_cont {n : ℕ} (e : (Fin n → Bool) → Bool) :
    Continuous (fun t => eventMarginal (bernoulliVectorWeight t n) e) := by
  have eq (t : ℝ) : eventMarginal (bernoulliVectorWeight t n) e =
      mean (bernoulliVectorWeight t n) (fun z => if e z then 1 else 0) := by
    unfold eventMarginal mean
    apply sum_congr rfl; intro z _; cases h : e z <;> simp [h]
  simp_rw [eq]
  exact bernoulli_product_mean_continuous _

private theorem actual_cont {h g m rem ell : ℕ} (o : Fin h) (y : ℕ) :
    Continuous (fun t => sourceArcVariance h g m rem ell o t y) := by
  unfold sourceArcVariance sourceCoordinateWeight
  apply continuous_finsetSum
  intro s _
  exact (event_cont _).mul (continuous_const.sub (event_cont _))

private theorem actual_nonnegative {h g m rem ell : ℕ} (o : Fin h) (y : ℕ) {t : ℝ}
    (ht : t∈Set.Icc 0 1) : 0≤sourceArcVariance h g m rem ell o t y := by
  unfold sourceArcVariance sourceCoordinateWeight
  apply sum_nonneg; intro s _
  have event {n : ℕ} (e : (Fin n → Bool) → Bool) : eventMarginal (bernoulliVectorWeight t n) e ∈ Set.Icc 0 1 := by
    unfold eventMarginal
    constructor
    · apply sum_nonneg; intro z _; split <;> simp [bernoulliVectorWeight_nonneg t ht]
    · apply le_trans _ (bernoulliVectorWeight_sum t n).le
      apply sum_le_sum; intro z _; split <;> simp [bernoulliVectorWeight_nonneg t ht]
  exact mul_nonneg (event _).1 (sub_nonneg.mpr (event _).2)

def arcError (g h : ℕ) := (2/π^2)*((9*π^2+1)/g)+(3*(g:ℝ)+1)/(4*h)

/-- Uniform integrated error in the same-class standard deviation, averaged
over every positive arc width. Owner counts may vary with the width. -/
theorem integrated_arc_root_error {g h m rem : ℕ} (o : Fin h) (y : ℕ → ℕ) (hg : 0<g)
    (hc : h.Coprime g) (hr : rem≤h) {lam0 : ℝ} (lp : 0<lam0) (lo : lam0≤(m:ℝ)/g^2) :
    let lam := (m:ℝ)/g^2
    (∫ t : ℝ in 0..1, (∑ i ∈ range (g-1),
      |sqrt (sourceArcVariance h g m rem (i+1) o t (y (i+1))/h)-
        sqrt (V (lam*v t) (((i+1:ℕ):ℝ)/g))|)/g) ≤
      16*arcError g h/sqrt ((1-exp (-4*π^2*lam0))/2) := by
  let lam := (m:ℝ)/g^2
  let c := (1-exp (-4*π^2*lam0))/2
  let e := arcError g h
  have ep : 0≤e := by dsimp [e,arcError]; positivity
  have cp : 0<c := by dsimp [c]; apply div_pos _ (by norm_num); apply sub_pos.mpr; apply exp_lt_one_iff.mpr; nlinarith only [mul_pos (sq_pos_of_pos pi_pos) lp]
  let A (j : ℕ) (t : ℝ) := sourceArcVariance h g m rem j o t (y j)/(h:ℝ)
  let f (t : ℝ) := (∑ i ∈ range (g-1),
    |sqrt (A (i+1) t)-profile lam (t,(((i+1:ℕ):ℝ)/g))|)/(g:ℝ)
  have ac (j : ℕ) : Continuous (A j) := (actual_cont o (y j)).div_const _
  have fc : Continuous f := by
    apply Continuous.div_const; apply continuous_finsetSum; intro i _
    exact ((ac _).sqrt.sub ((profile_cont lam).comp (continuous_id.prodMk continuous_const))).abs
  have eq (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      f t = (∑ i ∈ range (g-1),|sqrt (A (i+1) t)-sqrt (V (lam*v t) (((i+1:ℕ):ℝ)/g))|)/g := by
    dsimp only [f]; simp_rw [profile_eq (lam:=lam) (by positivity : 0≤lam) ht]
  have basic (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : f t ≤ (4*e/sqrt c)/sqrt (v t) := by
    have mem : t∈Set.Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
    have vp := mul_pos ht.1 (sub_pos.mpr ht.2)
    have vhi : v t≤1 := by unfold v; nlinarith [sq_nonneg (t-1/2)]
    rw [eq t mem]
    have bound := ArcAveraging.averaged_heat_error g hg (fun j => A j t) lp lo vp vhi ep
      (fun j _ _ => div_nonneg (actual_nonnegative o (y j) mem) (Nat.cast_nonneg _))
      (fun j _ hj => physical_arc_error (m:=m) o (y j) hg hc hj.le hr mem)
    apply bound.trans_eq
    rw [show (1-exp (-4*π^2*lam0))*(t*(1-t))/2=c*v t by dsimp [c,v]; ring,sqrt_mul cp.le]
    ring
  have integ := integrated_threshold (show 0≤4*e/sqrt c by positivity) (fc.intervalIntegrable 0 1) basic
  have replacement := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (fun t ht => eq t (by simpa using ht))
  change (∫ t : ℝ in 0..1, (∑ i ∈ range (g-1),|sqrt (A (i+1) t)-sqrt (V (lam*v t) (((i+1:ℕ):ℝ)/g))|)/g) ≤ 16*e/sqrt c
  rw [←replacement]
  exact integ.trans_eq (by ring)

end Shellsort.F09.Rate
end
