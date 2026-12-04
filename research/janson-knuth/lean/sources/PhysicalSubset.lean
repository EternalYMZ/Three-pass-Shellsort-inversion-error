import JKSign.Physical
import Mathlib.Data.Nat.Dist
import IntegerRule

/-! Ranks of the actual lower-key sets and the Bernstein coefficients of the executed last pass. -/
noncomputable section
namespace Shellsort.JK.Certified
open scoped BigOperators
open MeasureTheory Finset

def others {n : ℕ} (i : Fin n) : Finset (Fin n) := univ.erase i

theorem others_card {n : ℕ} (i : Fin n) : (others i).card = n-1 := by simp [others]

theorem subset_no_pivot {n : ℕ} (i : Fin n) (B : Finset (Fin n)) :
    B ⊆ others i ↔ i ∉ B := by
  constructor
  · intro h hi
    exact Finset.notMem_erase i univ (h hi)
  · intro hi j hj
    exact mem_erase.mpr ⟨fun e => hi (e ▸ hj), mem_univ _⟩

theorem sum_tagged_powerset {n : ℕ} {M : Type*} [AddCommMonoid M] (i : Fin n)
    (F : Finset (Fin n) → M) :
    (∑ B : TaggedSubset i, F B.val) = ∑ B ∈ (others i).powerset, F B := by
  apply sum_bij (fun B _ => B.val)
  · intro B _
    exact mem_powerset.mpr ((subset_no_pivot i B.val).mpr B.property)
  · intro B _ C _ h
    exact Subtype.ext h
  · intro B hB
    exact ⟨⟨B, (subset_no_pivot i B).mp (mem_powerset.mp hB)⟩, mem_univ _, rfl⟩
  · intro _ _
    rfl

/-- True reward of one original pivot slot, summed over all positive arc widths. -/
def pivotReward {n : ℕ} (h g : ℕ) (i : Fin n) (B : Finset (Fin n)) : ℕ :=
  ∑ ell ∈ (range g).erase 0, Nat.dist (taggedSubsetArcCount h g ell i B) (h*ell/g)

theorem cast_count_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem cast_pivotReward {n : ℕ} (h g : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    (pivotReward h g i B : ℝ) =
      ∑ ell ∈ (range g).erase 0, |(taggedSubsetArcCount h g ell i B : ℝ)-((h*ell/g:ℕ):ℝ)| := by
  simp only [pivotReward, Nat.cast_sum, cast_count_dist]

/-- The cost in the left side is the executed ordinary insertion pass after the two named sorts. -/
def actualCost (n h g : ℕ) : ℝ := uniformAverage (fun p : RankPlacement n =>
  (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ))

theorem actualCost_pivot_sum (n h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) :
    2*actualCost n h g = ∑ i : Fin n, uniformAverage (fun p : RankPlacement n =>
      (pivotReward h g i (tagLowerState p i).val : ℝ)) := by
  have one (p : RankPlacement n) :
      2*(gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ) =
        ∑ i : Fin n, (pivotReward h g i (tagLowerState p i).val : ℝ) := by
    rw [two_mul_lastCost_eq_sum_taggedArc p h g hh hg hc]
    apply sum_congr rfl
    intro i _
    rw [cast_pivotReward]
    let F (ell : ℕ) := |(taggedSubsetArcCount h g ell i (tagLowerState p i).val : ℝ)-
      ((h*ell/g:ℕ):ℝ)|
    have he := sum_erase_add (range g) F (mem_range.mpr hg)
    have hz : F 0 = 0 := by simp [F, taggedSubsetArcCount, bitCount, pivotArcHit, pivotArcSites]
    rw [hz, add_zero] at he
    exact he.symm
  unfold actualCost
  rw [← uniformAverage_const_mul]
  simp_rw [one]
  unfold uniformAverage
  rw [sum_comm, sum_div]

/-- The remaining positions are the original slots other than the marked one. -/
def slotThreshold {n : ℕ} (h g : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
    (fun z => (pivotReward h g i (subsetOfBits i z) : ℝ))

theorem slotThreshold_powerset {n : ℕ} (h g : ℕ) (i : Fin n) (t : ℝ) :
    slotThreshold h g i t = ∑ B ∈ (others i).powerset,
      t^B.card * (1-t)^(n-1-B.card) * (pivotReward h g i B : ℝ) := by
  let F (B : Finset (Fin n)) := t^B.card*(1-t)^(n-1-B.card)*(pivotReward h g i B : ℝ)
  have cardO : Fintype.card {j : Fin n // j ≠ i} = n-1 := by
    have hc := omittedPosition_card i
    rw [Fintype.card_fin] at hc
    omega
  calc
    _ = ∑ z, F ((omittedBitsSubsetEquiv i) z).val := by
      apply sum_congr rfl
      intro z _
      rw [bernoulli_product_weight_eq, cardO]
      simp only [F, omittedBitsSubsetEquiv_card]
      rfl
    _ = ∑ B : TaggedSubset i, F B.val :=
      (omittedBitsSubsetEquiv i).sum_comp (fun B : TaggedSubset i => F B.val)
    _ = _ := sum_tagged_powerset i F

theorem uniform_slot_integral {n : ℕ} (h g : ℕ) (i : Fin n) :
    uniformAverage (fun p : RankPlacement n => (pivotReward h g i (tagLowerState p i).val : ℝ)) =
      ∫ t : ℝ in 0..1, slotThreshold h g i t := by
  exact uniform_tagged_bernoulli_mixture i (fun B => (pivotReward h g i B.val : ℝ))

def rankReward {n : ℕ} (h g : ℕ) (i : Fin n) (k : ℕ) : ℕ :=
  ∑ B ∈ (others i).powersetCard k, pivotReward h g i B

def rankTotal (n h g k : ℕ) : ℕ := ∑ i : Fin n, rankReward h g i k

/-- Unnormalised integer coefficient sum divided by the number of slots, the modulus,
and the exact number of k-subsets of the other n-1 positions. -/
def coefficient (n h g : ℕ) (k : Fin (n-1+1)) : ℝ :=
  (rankTotal n h g k.val : ℝ) / ((n:ℝ)*g*((n-1).choose k.val : ℝ))

def thresholdCost (n h g : ℕ) (t : ℝ) : ℝ := (∑ i : Fin n, slotThreshold h g i t)/((n:ℝ)*g)

theorem slotThreshold_by_rank {n : ℕ} (h g : ℕ) (i : Fin n) (t : ℝ) :
    slotThreshold h g i t = ∑ k : Fin (n-1+1),
      t^k.val*(1-t)^(n-1-k.val)*(rankReward h g i k.val : ℝ) := by
  let f (k : ℕ) := t^k*(1-t)^(n-1-k)*(rankReward h g i k : ℝ)
  let V (B : Finset (Fin n)) := t^B.card * (1-t)^(n-1-B.card) * (pivotReward h g i B : ℝ)
  have hm (B : Finset (Fin n)) (hB : B ∈ (others i).powerset) : B.card ∈ range (n-1+1) := by
    have z := card_le_card (mem_powerset.mp hB)
    rw [others_card] at z
    exact mem_range.mpr (Nat.lt_succ_of_le z)
  have grouped := sum_fiberwise_of_maps_to (s := (others i).powerset) (t := range (n-1+1))
    (g := Finset.card) hm V
  calc
    _ = ∑ B ∈ (others i).powerset, V B := slotThreshold_powerset h g i t
    _ = ∑ k ∈ range (n-1+1), ∑ B ∈ (others i).powersetCard k, V B := by
      simpa only [powersetCard_eq_filter] using grouped.symm
    _ = ∑ k ∈ range (n-1+1), f k := by
      apply sum_congr rfl
      intro k _
      simp only [f, rankReward, Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro B hB
      simp only [V, (mem_powersetCard.mp hB).2]
    _ = _ := (Fin.sum_univ_eq_sum_range f _).symm

/-- No unknown coefficients or probabilistic premises occur in the Bernstein representation. -/
theorem thresholdCost_bernstein (n h g : ℕ) (hn : 0<n) (hg : 0<g) (t : ℝ) :
    thresholdCost n h g t = mean (BernQuad.binomialLaw (n-1) t) (coefficient n h g) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hg' : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold thresholdCost
  simp_rw [slotThreshold_by_rank]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  have ch : ((n-1).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k.val ≤ n-1 by have := k.isLt; omega)).ne'
  simp only [BernQuad.binomialLaw, F09Second.countMass, coefficient, rankTotal, Nat.cast_sum]
  field_simp

theorem thresholdCost_continuous (n h g : ℕ) : Continuous (thresholdCost n h g) := by
  unfold thresholdCost
  simp_rw [slotThreshold_powerset]
  fun_prop

/-- Global normalisation used by the quadrature evaluator. -/
theorem normalized_actual_integral (n h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) :
    2*actualCost n h g / ((n:ℝ)*g) = ∫ t : ℝ in 0..1, thresholdCost n h g t := by
  rw [actualCost_pivot_sum n h g hh hg hc]
  simp_rw [uniform_slot_integral]
  unfold thresholdCost
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum]
  intro i _
  apply Continuous.intervalIntegrable
  change Continuous (fun t => slotThreshold h g i t)
  simp_rw [slotThreshold_powerset]
  fun_prop

theorem normalized_actual_uniform_rank (n h g : ℕ) (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : Nat.Coprime h g) :
    2*actualCost n h g / ((n:ℝ)*g) =
      mean (BernQuad.uniformLaw (n-1)) (coefficient n h g) := by
  rw [normalized_actual_integral n h g hh hg hc]
  simp_rw [thresholdCost_bernstein n h g hn hg, BernQuad.integral_bernstein_cost]

theorem coefficient_nonneg (n h g : ℕ) (k : Fin (n-1+1)) : 0 ≤ coefficient n h g k := by
  unfold coefficient
  positivity

/-- Any deterministic upper bound on each genuine pivot reward gives the same normalized
bound on every conditional-rank coefficient. -/
theorem coefficient_le_of_pivot (n h g : ℕ) (hn : 0<n) (hg : 0<g) (K : ℝ)
    (hK : ∀ (i : Fin n) (B : Finset (Fin n)), i ∉ B → (pivotReward h g i B : ℝ) ≤ K)
    (k : Fin (n-1+1)) : coefficient n h g k ≤ K/(g:ℝ) := by
  have hc : 0 < (n-1).choose k.val := Nat.choose_pos (by have := k.isLt; omega)
  have card (i : Fin n) : ((others i).powersetCard k.val).card = (n-1).choose k.val := by
    rw [card_powersetCard, others_card]
  have hsum : (rankTotal n h g k.val : ℝ) ≤ n * (((n-1).choose k.val : ℝ)*K) := by
    unfold rankTotal
    push_cast
    calc
      _ ≤ ∑ _i : Fin n, ((n-1).choose k.val : ℝ)*K := by
        apply sum_le_sum
        intro i _
        unfold rankReward
        push_cast
        calc
          _ ≤ ∑ _B ∈ (others i).powersetCard k.val, K := by
            apply sum_le_sum
            intro B hB
            exact hK i B ((subset_no_pivot i B).mp (mem_powersetCard.mp hB).1)
          _ = _ := by simp [card, nsmul_eq_mul]
      _ = _ := by simp [nsmul_eq_mul]
  have ng : 0 < (n:ℝ)*g*((n-1).choose k.val : ℝ) := by positivity
  have gg : 0 < (g:ℝ) := by exact_mod_cast hg
  unfold coefficient
  apply (div_le_div_iff₀ ng gg).mpr
  calc
    _ ≤ (n * (((n-1).choose k.val : ℝ)*K))*g := mul_le_mul_of_nonneg_right hsum gg.le
    _ = _ := by ring

end Shellsort.JK.Certified
end
