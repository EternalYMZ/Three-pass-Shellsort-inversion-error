import CrossNormalRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

/-- Numerator of the integrable error envelope, with the actual quotient m
and ragged physical classes retained. -/
def finalNumerator (d H G m : ℕ) (l M : ℝ) :=
  sameNumerator H G l (2*Stein.errorConstant)+
    ((d:ℝ)-1)*(ownerError H G m+crossNumerator G H m l M)

/-- Finite true final-pass error for arbitrary common divisor d. All local
Gaussian, physical variance, owner, and spatial integration estimates have
been discharged. Only the shape of the heat-clock window is assumed. -/
theorem fixed_divisor_last_error {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (hc : H.Coprime G) {l M : ℝ} (lp : 0<l) (lo : l≤((n/(d*H):ℕ):ℝ)/G^2)
    (clk : ((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    let m := n/(d*H)
    let lam := (m:ℝ)/G^2
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost
        (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H) -
        (J lam+((d:ℝ)-1)*L lam)| ≤ 2*finalNumerator d H G m l M+1/(sqrt (2*π)*(G:ℝ)) := by
  let m := n/(d*H)
  let B := 2*Stein.errorConstant
  have b0 : 0≤B := mul_nonneg (by norm_num) Stein.errorConstant_nonneg
  have arc0 : 0≤arcError G H := by dsimp [arcError];positivity
  have ref0 : 0≤referenceError G H m := by dsimp [referenceError];positivity
  have vs : 0≤M := (by positivity : 0≤((m+1:ℕ):ℝ)/(G:ℝ)^2).trans clk
  have c0 : 0≤crossFloor l M := by unfold crossFloor;positivity
  have s0 : 0≤sameNumerator H G l B := by dsimp [sameNumerator]; positivity
  have o0 : 0≤ownerError H G m := by dsimp [ownerError];positivity
  have n0 : 0≤crossNumerator G H m l M := by
    dsimp [crossNumerator,visitThird]; positivity [Stein.errorConstant_nonneg]
  have d0 : (0:ℝ)≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have all0 : 0≤finalNumerator d H G m l M := by unfold finalNumerator;change 0≤sameNumerator _ _ _ B+_;positivity
  obtain ⟨same,avg⟩ := same_field_budget gp hc lp lo b0 indicator_normal
  apply last_error_from_class_fields np dp hp gp hc (lp.le.trans lo) all0
    (fun t k => sameEnvelope H G k l B t) (fun t => crossNumerator G H m l M/sqrt (v t)) same
  · intro t ht _ a ha b hb near j hj k hk carry co
    exact cross_normal_error hp gp hc hj hk ha hb near ht co lp lo clk
  · intro t ht
    have vp : 0<v t := mul_pos ht.1 (sub_pos.mpr ht.2)
    have vh : sqrt (v t)≤1 := sqrt_le_one.mpr (by unfold v;nlinarith only [sq_nonneg (t-1/2)])
    have owner : ownerError H G m ≤ ownerError H G m/sqrt (v t) :=
      (le_div_iff₀ (sqrt_pos.mpr vp)).mpr (mul_le_of_le_one_right o0 vh)
    apply (add_le_add (avg t ht) (mul_le_mul_of_nonneg_left (add_le_add owner le_rfl) d0)).trans_eq
    dsimp only [finalNumerator,B];ring

end Shellsort.F09.Rate
end