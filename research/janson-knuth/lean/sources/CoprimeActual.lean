import CoprimeRate
import AbsoluteMoment

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

theorem indicator_normal : IndicatorNormalBound (2*Stein.errorConstant) := by
  intro h L t ht e
  let w (s : Fin h) := bernoulliVectorWeight t (L s)
  let z (s : Fin h) (a : Fin (L s) → Bool) := if e s a then (1:ℝ) else 0
  let p (s : Fin h) := eventMarginal (w s) (e s)
  let X (s : Fin h) (a : Fin (L s) → Bool) := z s a-p s
  have w0 (s : Fin h) := bernoulliVectorWeight_nonneg t ht (L s)
  have w1 (s : Fin h) := bernoulliVectorWeight_sum t (L s)
  have one (s : Fin h) (a : Fin (L s) → Bool) : z s a ∈ Set.Icc 0 1 := by dsimp [z]; split <;> norm_num
  have m (s : Fin h) : mean (w s) (z s)=p s := indicator_mean .. 
  have p0 (s : Fin h) : 0≤p s := by rw [←m]; exact sum_nonneg (fun a _ => mul_nonneg (w0 s _) (one s a).1)
  have p1 (s : Fin h) : p s≤1 := by
    rw [←m]; exact (phaseMean_mono (w s) (w0 s) (fun a => (one s a).2)).trans_eq (mean_const _ (w1 _) _)
  have cap (s : Fin h) (a : Fin (L s) → Bool) : |X s a|≤1 := by
    dsimp [X]; rw [abs_le]; constructor <;> linarith only [p0 s,p1 s,(one s a).1,(one s a).2]
  have cent (s : Fin h) : mean (w s) (X s)=0 := by
    change mean (w s) (fun a => z s a-p s)=0
    rw [mean_sub,mean_const _ (w1 s),m,sub_self]
  have var (s : Fin h) : mean (w s) (fun a => X s a^2) = p s*(1-p s) := by
    change mean (w s) (fun a => (z s a-p s)^2) = _
    rw [←m]; change centeredSecond (w s) (z s) = _
    have sq : secondMoment (w s) (z s)=mean (w s) (z s) := by
      unfold secondMoment mean; apply sum_congr rfl;intro a _
      dsimp only [z]; split <;> norm_num
    rw [centeredSecond_identity _ _ (w1 s),sq];ring
  simpa only [mul_one] using (Stein.normal_abs_bounded w X w0 w1 cent (sum_congr rfl (fun s _ => var s))
    zero_le_one cap)

/-- The actual normalized final-pass mean at every positive coprime pair, for
a finite array, with its explicit critical-window rate and no normal-law input. -/
theorem coprime_last_error {n H G : ℕ} (np : 0<n) (hp : 0<H) (gp : 0<G) (hc : H.Coprime G)
    {l : ℝ} (lp : 0<l) (lo : l≤((n/H:ℕ):ℝ)/G^2) :
    let C := (4+2*Stein.errorConstant)/sqrt H + sqrt (2/π)*4*arcError G H/sqrt (heatFloor l)
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p H) G) 1 (by decide):ℝ))/
      ((n:ℝ)*G*sqrt H)-J (((n/H:ℕ):ℝ)/G^2)|≤2*C+1/(sqrt (2*π)*(G:ℝ)) :=
  coprime_last_from_indicator np hp gp hc lp lo (mul_nonneg (by norm_num) Stein.errorConstant_nonneg) indicator_normal

end Shellsort.F09.Rate
end