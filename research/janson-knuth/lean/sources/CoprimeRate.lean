import ArcNormalRate

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

theorem same_kernel (lam t x : ℝ) :
    targetClassKernel 0 lam t x=sqrt (2/π)*sqrt (V (lam*v t) x) := by
  simp only [targetClassKernel,ite_true]
  rw [sqrt_div (by norm_num),sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have a := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have p := sqrt_pos.mpr pi_pos
  have q := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  congr 1; field_simp; nlinarith

def sameNumerator (H G : ℕ) (l B : ℝ) :=
  (4+B)/sqrt H+4*(sqrt (2/π)*arcError G H/sqrt (heatFloor l))

def sameEnvelope (H G ell : ℕ) (l B t : ℝ) :=
  (4+B)/sqrt H + (sqrt (2/π)*arcError G H/sqrt (heatFloor l)/sqrt (v t))*widthWeight G ell

theorem same_field_budget {H G m : ℕ} (gp : 0<G) (hc : H.Coprime G)
    {l B : ℝ} (lp : 0<l) (lo : l≤(m:ℝ)/G^2) (B0 : 0≤B) (normal : IndicatorNormalBound B) :
    (∀ t ∈ Set.Ioo 0 1, ∀ ell<G, ∀ r≤H, ∀ (o : Fin H) y,
      |sameArcMean H G m r ell o y t-targetClassKernel 0 ((m:ℝ)/G^2) t ((ell:ℝ)/G)|≤sameEnvelope H G ell l B t) ∧
    (∀ t ∈ Set.Ioo 0 1, (∑ k ∈ range G,sameEnvelope H G k l B t)/(G:ℝ)≤sameNumerator H G l B/sqrt (v t)) := by
  let lam := (m:ℝ)/G^2
  let c := sqrt (2/π)
  let b := (4+B)/sqrt H
  let a := c*arcError G H/sqrt (heatFloor l)
  let C := b+4*a
  let E := fun t ell => b+(a/sqrt (v t))*widthWeight G ell
  have arc0 : 0≤arcError G H := by dsimp [arcError]; positivity
  have a0 : 0≤a := by dsimp [a,c];positivity
  have b0 : 0≤b := by dsimp [b];positivity
  have same (t : ℝ) (ht : t∈Set.Ioo 0 1) (ell : ℕ) (he : ell<G) (r : ℕ) (hr : r≤H) (o : Fin H) (y : ℕ) :
      |sameArcMean H G m r ell o y t-targetClassKernel 0 lam t ((ell:ℝ)/G)|≤E t ell := by
    rw [same_kernel]
    have row :=  arc_physical_normal_error (m:=m) gp hc hr he o y ⟨ht.1.le,ht.2.le⟩ normal
    have rt := arc_root_at_width (m:=m) gp hc hr he o y ht lp lo
    apply (abs_sub_le _ (c*sqrt (sourceArcVariance H G m r ell o t y/H)) _).trans
    apply add_le_add row
    rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left rt (sqrt_nonneg _)).trans_eq (by dsimp [a,c];ring)
  have cap (t : ℝ) (ht : t∈Set.Ioo 0 1) : (∑ k ∈ range G,E t k)/(G:ℝ)≤C/sqrt (v t) := by
    have A := width_average G gp
    have gp' : (G:ℝ)≠0 := by exact_mod_cast gp.ne'
    have vp : 0<v t := mul_pos ht.1 (sub_pos.mpr ht.2)
    have vh : sqrt (v t)≤1 := sqrt_le_one.mpr (by unfold v; nlinarith [sq_nonneg (t-1/2)])
    have bL : b≤b/sqrt (v t) := (le_div_iff₀ (sqrt_pos.mpr vp)).mpr (mul_le_of_le_one_right b0 vh)
    dsimp only [E]
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,add_div,mul_div_cancel_left₀ _ gp',mul_div_assoc]
    have aL := mul_le_mul_of_nonneg_left A (div_nonneg a0 (sqrt_nonneg (v t)))
    exact (add_le_add bL aL).trans_eq (by dsimp [C]; ring)
  exact ⟨same,cap⟩

/-- Explicit finite final-pass rate at coprime gaps, in terms of the
universal normal bound for centered independent indicator sums. -/
theorem coprime_last_from_indicator {n H G : ℕ} (np : 0<n) (hp : 0<H) (gp : 0<G) (hc : H.Coprime G)
    {l B : ℝ} (lp : 0<l) (lo : l≤((n/H:ℕ):ℝ)/G^2) (B0 : 0≤B) (normal : IndicatorNormalBound B) :
    let C := (4+B)/sqrt H + sqrt (2/π)*4*arcError G H/sqrt (heatFloor l)
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p H) G) 1 (by decide):ℝ))/
      ((n:ℝ)*G*sqrt H)-J (((n/H:ℕ):ℝ)/G^2)|≤2*C+1/(sqrt (2*π)*(G:ℝ)) := by
  have arc0 : 0≤arcError G H := by dsimp [arcError];positivity
  have c0 : 0≤sameNumerator H G l B := by dsimp [sameNumerator]; positivity
  obtain ⟨same,cap⟩ := same_field_budget gp hc lp lo B0 normal
  have res := last_error_from_class_fields (d:=1) np (by decide) hp gp hc (lp.le.trans lo) c0
    (fun t ell => sameEnvelope H G ell l B t) (fun _ => 0)
    (fun t ht ell he r hr o y => by simpa only [one_mul] using same t ht ell he r hr o y)
    (fun _ _ h => by omega)
    (fun t ht => by simpa only [Nat.cast_one,sub_self,zero_mul,add_zero] using cap t ht)
  simp only [one_mul,Nat.cast_one,sub_self,zero_mul,add_zero] at res
  apply res.trans_eq
  dsimp [sameNumerator];ring

end Shellsort.F09.Rate
end