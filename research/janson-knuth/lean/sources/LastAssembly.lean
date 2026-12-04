import SpatialGridRate
import ThresholdRate
import Shellsort.F09PhaseIntegrationTags

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset Set MeasureTheory
open scoped BigOperators

def tagError (n d H G : ℕ) (lam t : ℝ) :=
  (∑ k ∈ range G, (∑ i : Fin n, ∑ c : Fin d,
    |targetClassPhaseMean n d H G k c.val i t-targetClassKernel c.val lam t ((k:ℝ)/G)|)/(n:ℝ))/(G:ℝ)

private def crossProfile (lam t : ℝ) :=
  let δ := max 0 (lam*v t)
  sqrt (δ+W δ)

private theorem cross_cont (lam : ℝ) : Continuous (crossProfile lam) := by
  let f := fun t => max 0 (lam*v t)
  have fc : Continuous f := by unfold f v; fun_prop
  exact (fc.add (W_continuousOn.comp_continuous fc (fun t => (show 0≤max 0 (lam*v t) from le_max_left ..)))).sqrt

private theorem cross_val {lam t : ℝ} (hl : 0≤lam) (ht : t∈Set.Icc 0 1) :
    crossProfile lam t = sqrt (lam*v t+W (lam*v t)) := by
  simp only [crossProfile,max_eq_right (mul_nonneg hl (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) : 0≤lam*v t)]

private theorem row_diff {n d H G : ℕ} (np : 0<n) (dp : 0<d) (k : ℕ) (lam t : ℝ) :
    |actualPhaseRow n d H G k t-phase_incident_kernel d lam t ((k:ℝ)/G)| ≤
      (∑ i : Fin n, ∑ c : Fin d,
        |targetClassPhaseMean n d H G k c.val i t-targetClassKernel c.val lam t ((k:ℝ)/G)|)/(n:ℝ) := by
  let K := fun c : Fin d => targetClassKernel c.val lam t ((k:ℝ)/G)
  let F := fun (i : Fin n) (c : Fin d) => targetClassPhaseMean n d H G k c.val i t
  have N : (0:ℝ)<n := by exact_mod_cast np
  rw [actualPhaseRow_eq_tag_classes _ _ _ _ _ dp,←phase_class_kernel_sum _ dp]
  change |(∑ i,1/(n:ℝ)*(∑ c,F i c))-(∑ c,K c)| ≤ _
  have center : (∑ c,K c) = (∑ i : Fin n, 1/(n:ℝ)*(∑ c,K c)) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  rw [center,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i : Fin n,(∑ c : Fin d, |F i c-K c|)/n := by
      apply sum_le_sum; intro i _
      rw [←mul_sub,←sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0≤1/(n:ℝ))]
      convert mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun c => F i c-K c) univ)
        (by positivity : 0≤1/(n:ℝ)) using 1; ring
    _ = _ := (sum_div ..).symm

/-- Finite end-to-end assembly from original tagged incidences to the actual last
pass. The only input bound concerns the average of the absolute local deviations,
with the integrable threshold weight stated explicitly. -/
theorem last_error_from_tags {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (cop : H.Coprime G) {lam C : ℝ} (hl : 0≤lam) (c0 : 0≤C)
    (localBound : ∀ t ∈ Set.Ioo (0:ℝ) 1, tagError n d H G lam t ≤ C/sqrt (v t)) :
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost
        (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H) -
        (J lam+((d:ℝ)-1)*L lam)| ≤ 2*C+1/(sqrt (2*π)*(G:ℝ)) := by
  let A := 2/sqrt (2*π)
  let B := ((d:ℝ)-1)*2/sqrt π
  let F := fun (t : ℝ) x => profile lam (t,x)
  let X := fun t => (∑ k ∈ range G,actualPhaseRow n d H G k t)/(G:ℝ)
  let U := fun t => A*gridMean G (F t)+B*crossProfile lam t
  let P := fun t => ∫ x : ℝ in 0..1,F t x
  let Z := fun t => A*P t+B*crossProfile lam t
  have old := actual_last_as_phase_grid n d H G np dp hp gp cop
  rw [old]
  have xc : Continuous X := (continuous_finsetSum _ (fun k _ => actualPhaseRow_continuous n d H G k)).div_const _
  have pcont : Continuous P := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=F) (profile_cont lam) 0 1
  have gr : Continuous (fun t => gridMean G (F t)) := by
    apply Continuous.div_const; apply continuous_finsetSum; intro k _
    exact (profile_cont lam).comp (continuous_id.prodMk continuous_const)
  have uc : Continuous U := (continuous_const.mul gr).add (continuous_const.mul (cross_cont lam))
  have zc : Continuous Z := (continuous_const.mul pcont).add (continuous_const.mul (cross_cont lam))
  have A0 : 0≤A := by dsimp [A]; positivity
  have gp' : (0:ℝ)<G := by exact_mod_cast gp
  have kgrid (t : ℝ) (ht : t∈Set.Icc 0 1) :
      (∑ k ∈ range G, phase_incident_kernel d lam t ((k:ℝ)/G))/(G:ℝ)=U t := by
    have eq (i : ℕ) : phase_incident_kernel d lam t ((i:ℝ)/G)=A*F t ((i:ℝ)/G)+B*crossProfile lam t := by
      dsimp only [F]; rw [profile_eq hl ht,cross_val hl ht]; unfold A B phase_incident_kernel; ring
    simp only [eq,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,U,gridMean]
    field_simp
  have diff (t : ℝ) (ht : t∈Set.Ioo 0 1) : |X t-U t|≤C/sqrt (v t) := by
    apply le_trans _ (localBound t ht)
    rw [←kgrid t ⟨ht.1.le,ht.2.le⟩]
    dsimp only [X,tagError]
    rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos gp']
    apply div_le_div_of_nonneg_right _ gp'.le
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun k _ => row_diff np dp k lam t))
  have e := integrated_threshold c0 ((xc.sub uc).abs.intervalIntegrable _ _) diff
  have u (t : ℝ) : |U t-Z t|≤A/G := by
    dsimp only [U,Z,P]; rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg A0]
    exact (mul_le_mul_of_nonneg_left (profile_grid_error G gp lam t) A0).trans_eq (by ring)
  have e2 := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one : (0:ℝ)≤1)
    ((uc.sub zc).abs.intervalIntegrable _ _) (intervalIntegrable_const (c:=A/G)) (fun t _ => u t)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul] at e2
  have norm_bound (f g : ℝ → ℝ) (fc : Continuous f) (gc : Continuous g) :
      |(∫ t : ℝ in 0..1,f t)-(∫ t : ℝ in 0..1,g t)| ≤ ∫ t : ℝ in 0..1,|f t-g t| := by
    rw [←intervalIntegral.integral_sub (fc.intervalIntegrable _ _) (gc.intervalIntegrable _ _)]
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (a:=(0:ℝ)) (b:=1) (f:=fun t => f t-g t) zero_le_one
  have zval : (∫ t : ℝ in 0..1,Z t)/2=J lam+((d:ℝ)-1)*L lam := by
    change (∫ t : ℝ in 0..1,A*P t+B*crossProfile lam t)/2=_
    rw [intervalIntegral.integral_add (f:=fun t => A*P t) (g:=fun t => B*crossProfile lam t) ((continuous_const.mul pcont).intervalIntegrable _ _)
      ((continuous_const.mul (cross_cont lam)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,J_eq hl]
    have cy := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1)
      (fun t ht => cross_val hl (show t∈Set.Icc 0 1 by simpa using ht))
    rw [cy]
    unfold A B L average P F; ring
  change |(∫ t : ℝ in 0..1,X t)/2-_|≤_
  rw [←zval,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have total := (abs_sub_le (∫ t : ℝ in 0..1,X t) (∫ t : ℝ in 0..1,U t)
    (∫ t : ℝ in 0..1,Z t)).trans (add_le_add ((norm_bound X U xc uc).trans e) ((norm_bound U Z uc zc).trans e2))
  apply (div_le_div_of_nonneg_right total (by norm_num : 0≤(2:ℝ))).trans_eq
  dsimp [A]; ring

end Shellsort.F09.Rate
end