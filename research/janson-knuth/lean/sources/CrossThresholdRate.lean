import ThresholdRate

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset MeasureTheory
open scoped BigOperators

private theorem visit_cont (h g j m rem : ℕ) : Continuous (referenceVisitVariance h g j m rem) := by
  unfold referenceVisitVariance
  apply continuous_finsetSum
  intro s _
  let L := sourceTrialLength m rem s
  let f := fun z : Fin L → Bool => (sourcePrefixCount h g j s (bitCount z):ℝ)
  have eq (t : ℝ) : centeredSecond (bernoulliVectorWeight t L) f =
      mean (bernoulliVectorWeight t L) (fun z => f z ^ 2) - (mean (bernoulliVectorWeight t L) f)^2 :=
    centeredSecond_identity _ _ (bernoulliVectorWeight_sum t L)
  change Continuous (fun t => centeredSecond (bernoulliVectorWeight t L) f)
  simp_rw [eq]
  exact (bernoulli_product_mean_continuous _).sub ((bernoulli_product_mean_continuous _).pow _)

/-- Threshold-averaged standard deviation of the difference of the two
independent complete fields, for arbitrary choices of physical class and target. -/
theorem integrated_cross_root_error {h g m j k a b : ℕ} (hp : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (hj : j<g) (hk : k<g) (ha : a≤h) (hb : b≤h)
    {lam0 : ℝ} (lp : 0<lam0) (lo : lam0≤(m:ℝ)/g^2) :
    let lam := (m:ℝ)/g^2
    (∫ t : ℝ in 0..1,
      |sqrt ((referenceVisitVariance h g j m a t+referenceVisitVariance h g k m b t)/h)-
        sqrt (2*(lam*v t+W (lam*v t)))|) ≤ 8*referenceError g h m/sqrt (2*lam0) := by
  let lam := (m:ℝ)/g^2
  let A := fun t => (referenceVisitVariance h g j m a t+referenceVisitVariance h g k m b t)/h
  let D := fun t => lam*v t
  let Z := fun t => 2*(D t+W (D t))
  let f := fun t => |sqrt (A t)-sqrt (Z t)|
  let E := referenceError g h m
  have ep : 0≤E := by dsimp [E,referenceError]; positivity
  have hp' : 0<(h:ℝ) := by exact_mod_cast hp
  have lam0' : 0≤lam := lp.le.trans lo
  have nonneg (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0≤D t :=
    mul_nonneg lam0' (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have cc : ContinuousOn f (Set.Icc 0 1) := by
    have dCont : Continuous D := by dsimp [D,v]; fun_prop
    have zCont : ContinuousOn Z (Set.Icc 0 1) := continuousOn_const.mul
      (dCont.continuousOn.add (W_continuousOn.comp dCont.continuousOn nonneg))
    have acon : Continuous A := ((visit_cont ..).add (visit_cont ..)).div_const _
    exact (acon.sqrt.continuousOn.sub zCont.sqrt).abs
  have fi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using cc
  have per (t : ℝ) (ht : t∈Set.Ioo 0 1) : f t ≤ (2*E/sqrt (2*lam0))/sqrt (v t) := by
    have vp : 0<v t := mul_pos ht.1 (sub_pos.mpr ht.2)
    have ht' : t∈Set.Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
    have visitPos (j' a' : ℕ) : 0≤referenceVisitVariance h g j' m a' t :=
      sum_nonneg fun s _ => centeredSecond_nonneg _ _ (bernoulliVectorWeight_nonneg t ht' _)
    have a0 : 0≤A t := div_nonneg (add_nonneg (visitPos _ _) (visitPos _ _)) hp'.le
    have floor : (2*lam0)*v t ≤ Z t := by
      dsimp [Z,D]
      linarith only [W_nonneg (nonneg t ht'),mul_le_mul_of_nonneg_right lo vp.le]
    have zpos : 0<2*lam0*v t := by positivity
    have hdiff := two_class_variance_error (m:=m) hp hg hc hj hk ha hb ht'
    apply (ArcAveraging.sqrt_variance_error a0 (zpos.trans_le floor)).trans
    calc
      _ ≤ 2*E/sqrt ((2*lam0)*v t) :=
        div_le_div₀ (by positivity) hdiff (sqrt_pos.mpr zpos) (sqrt_le_sqrt floor)
      _ = _ := by rw [sqrt_mul (by positivity : 0≤2*lam0)]; ring
  exact (integrated_threshold (by positivity) fi per).trans_eq (by ring)

/-- A bounded heat clock gives a uniform constant multiplying 1/g+g/h. -/
theorem reference_error_window {h g m : ℕ} (hg : 0<g) (hp : 0<h) {M : ℝ}
    (hM : ((m+1:ℕ):ℝ)/(g:ℝ)^2≤M) :
    referenceError g h m ≤ (1+(9*π^2+1)/(2*π^2)+3*(1+2*M))*(1/(g:ℝ)+(g:ℝ)/h) := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hp' : (0:ℝ)<h := by exact_mod_cast hp
  have gr : (1:ℝ)≤g := by exact_mod_cast hg
  have z : 0≤M := (by positivity : 0≤((m+1:ℕ):ℝ)/(g:ℝ)^2).trans hM
  have G : 1/(g:ℝ)^2≤1/(g:ℝ) :=
    one_div_le_one_div_of_le gp (by nlinarith only [mul_le_mul_of_nonneg_left gr gp.le])
  have cross := mul_le_mul_of_nonneg_left hM (by positivity : 0≤6*((g:ℝ)/h))
  let C := (9*π^2+1)/(2*π^2)
  have cpos : 0≤C := by dsimp [C]; positivity
  have A : 0≤(1+C)*((g:ℝ)/h) := by positivity
  have B : 0≤3*(1+2*M)*(1/(g:ℝ)) := by positivity
  dsimp only [referenceError]
  change _ ≤ (1+C+3*(1+2*M))*(1/(g:ℝ)+(g:ℝ)/h)
  have corr : 1/(2*π^2)*((9*π^2+1)/g)=C*(1/(g:ℝ)) := by dsimp [C]; ring
  rw [corr]
  rw [show 3*(g:ℝ)*(1+2*((m+1:ℕ):ℝ)/g^2)/h = 3*((g:ℝ)/h)+6*((g:ℝ)/h)*(((m+1:ℕ):ℝ)/g^2) by ring]
  linarith only [G,cross,A,B]

end Shellsort.F09.Rate
end