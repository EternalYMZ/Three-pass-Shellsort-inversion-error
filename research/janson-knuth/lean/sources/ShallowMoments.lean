import ArcDeviation
import ShortArrays

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

/-- Hoeffding convex order costs at most three shifts at any arc when
the true sum of the hit probabilities has drift at most two. -/
theorem bernoulli_drift_upper {N : ℕ} (p : Fin N → ℝ) (q K : ℝ)
    (hN : 0<N) (hp : ∀ i, p i∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1)
    (drift : |∑ i, (p i-q)|≤2) :
    mean (productWeight (fun s => bernoulliWeight (p s))) (fun z => |(bitCount z:ℝ)-K|) ≤
      mean (bernoulliVectorWeight q N) (fun z => |(bitCount z:ℝ)-K|)+3 := by
  let r := (∑ i, p i)/(N:ℝ)
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have hr : r∈Set.Icc 0 1 := ⟨div_nonneg (sum_nonneg (fun i _ => (hp i).1)) np.le,
    (div_le_one np).mpr ((sum_le_sum (s:=univ) (fun i _ => (hp i).2)).trans_eq (by simp))⟩
  have eq : ∑ i, p i = (N:ℝ)*r := by dsimp [r]; field_simp
  have matched := bernoulli_convex_order p r hp hr eq (fun k : ℕ => |(k:ℝ)-K|) (by
    intro k
    have mid := abs_add_le ((k:ℝ)-K) ((k:ℝ)+2-K)
    rw [show (k:ℝ)-K+(k+2-K)=2*(k+1-K) by ring, abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at mid
    push_cast
    linarith only [mid])
  have same : ∑ _i : Fin N, (r-q) = ∑ i, (p i-q) := by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq]
  have both : |∑ _i : Fin N, (r-q)|≤2 := same.symm ▸ drift
  have cou := bernoulli_arc_coupling (fun _ : Fin N => r) q |r-q| K (fun _ => hr) hq
    (fun _ => le_rfl) both
  have cap : (N:ℝ)*|r-q|≤2 := by
    rw [← abs_of_nonneg np.le, ← abs_mul]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using both
  have s : sqrt (3*(N:ℝ)*|r-q|)≤3 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [cap]⟩
  change |mean (bernoulliVectorWeight r N) _ - mean (bernoulliVectorWeight q N) _| ≤ _ at cou
  exact matched.trans (by linarith only [(abs_le.mp cou).2,s])

/-- At a low threshold a Bernoulli source has variance bounded by the
expected number of successful elementary trials, for every Boolean event of its count. -/
theorem zero_event_variance (L : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) (E : ℕ → Bool) :
    let u := eventMarginal (bernoulliVectorWeight t L) (fun z => E (bitCount z))
    u*(1-u) ≤ (L:ℝ)*t := by
  let w := bernoulliVectorWeight t L
  let u := eventMarginal w (fun z => E (bitCount z))
  let v := fun z : Fin L → Bool => if E (bitCount z) then (1:ℝ) else 0
  have pos := bernoulliVectorWeight_nonneg t ht L
  have norm := bernoulliVectorWeight_sum t L
  have uv : mean w v = u := by simp [u,v,eventMarginal,mean,mul_ite]
  have cnt := phase_bitCount_mean L t
  change u*(1-u) ≤ _
  by_cases e : E 0 = true
  · have a (z : Fin L → Bool) : 1-v z ≤ (bitCount z:ℝ) := by
      by_cases c : bitCount z=0
      · simp [v,c,e]
      · have b : (1:ℝ)≤bitCount z := by exact_mod_cast (show 1≤bitCount z by omega)
        dsimp [v]; split <;> linarith
    have d := phaseMean_mono w pos a
    rw [mean_sub,mean_const w norm,uv] at d
    change 1-u ≤ mean (bernoulliVectorWeight t L) _ at d
    rw [cnt] at d
    nlinarith only [d,sq_nonneg (1-u)]
  · have a (z : Fin L → Bool) : v z ≤ (bitCount z:ℝ) := by
      by_cases c : bitCount z=0
      · simp [v,c,e]
      · have b : (1:ℝ)≤bitCount z := by exact_mod_cast (show 1≤bitCount z by omega)
        dsimp [v]; split <;> linarith
    have d := phaseMean_mono w pos a
    rw [uv] at d
    change u ≤ mean (bernoulliVectorWeight t L) _ at d
    rw [cnt] at d
    nlinarith only [d,sq_nonneg u]

theorem physical_hit_variance_small {n N : ℕ} (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (y : ℕ) (s : Fin N) :
    let p := physicalHitProbability g ell i t y s
    p*(1-p) ≤ ((n/(N+1):ℕ)+1:ℝ)*t := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let j := o.succAbove s
  let L := sourceTrialLength (n/h) (n%h) j.val
  let E := fun b => pivotArcHit h g o.val ell y j.val b
  apply (zero_event_variance L t ht E).trans
  apply mul_le_mul_of_nonneg_right _ ht.1
  dsimp [L,sourceTrialLength,h]
  split <;> push_cast <;> linarith

theorem bernoulli_abs_of_variance {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, p i∈Set.Icc 0 1)
    (K C V : ℝ) (drift : |(∑ i, p i)-K|≤C)
    (variance : ∑ i, p i*(1-p i)≤V) :
    mean (productWeight (fun s => bernoulliWeight (p s))) (fun z => |(bitCount z:ℝ)-K|) ≤
      sqrt V + C := by
  let w := fun s => bernoulliWeight (p s)
  let X := fun (i : Fin N) (b : Bool) => (if b then (1:ℝ) else 0) - p i
  let Y := fun z : Fin N → Bool => ∑ i, X i (z i)
  let P := productWeight w
  have norm := productWeight_sum w (fun i => bernoulliWeight_sum (p i))
  have pos := productWeight_nonneg w (fun i => bernoulliWeight_nonneg _ (hp i))
  have m (i : Fin N) : mean (w i) (X i)=0 := by simp [w,X,mean,bernoulliWeight]; ring
  have v (i : Fin N) : centeredSecond (w i) (X i)=p i*(1-p i) := by
    simp [centeredSecond,w,X,mean,bernoulliWeight]; ring
  have mp : mean P Y=0 := by
    simpa only [P,Y,m,sum_const_zero] using productWeight_mean_sum w X (fun i => bernoulliWeight_sum (p i))
  have s := productWeight_variance_sum w X (fun i => bernoulliWeight_sum (p i))
  change centeredSecond P Y = _ at s
  simp only [v] at s
  simp only [centeredSecond,mp,sub_zero] at s
  have vn : 0≤V := (sum_nonneg (fun i _ => mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2))).trans variance
  have a : mean P (fun z => |Y z|) ≤ sqrt V := by
    apply absMean_le_of_second P Y pos norm _ (sqrt_nonneg _)
    rw [Real.sq_sqrt vn]
    exact s.le.trans variance
  have ct (z : Fin N → Bool) : (bitCount z:ℝ) = Y z + ∑ i, p i := by
    dsimp [Y,X,bitCount]
    rw [sum_sub_distrib,sub_add_cancel,Nat.cast_sum]
    apply sum_congr rfl
    intro i _; split <;> norm_num
  have b (z : Fin N → Bool) : |(bitCount z:ℝ)-K| ≤ |Y z|+C := by
    rw [ct,add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add_right drift _)
  apply (phaseMean_mono P pos b).trans
  rw [mean_add,mean_const P norm]
  linarith only [a]

end Shellsort.JK
