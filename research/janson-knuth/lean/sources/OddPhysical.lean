import ThreeTwoParity

/-! Physical endpoint parity for every odd first gap and second gap two. -/
noncomputable section
namespace Shellsort.JK.Certified.Parity
open scoped BigOperators
open Finset

def lengthAt (n h s : ℕ) : ℕ := sourceTrialLength (n/h) (n%h) s

/-- Probability that source s ends at the odd residue modulo two. -/
def black (n h s : ℕ) (t : ℝ) : ℝ := (1-(-1:ℝ)^s*(1-2*t)^(lengthAt n h s))/2

def blackBit (s k : ℕ) : Bool := decide ((s+k)%2=1)

private theorem phaseSign (k : ℕ) : (-1:ℝ)^k = if k%2=1 then -1 else 1 := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · subst k
    rw [← two_mul, pow_mul]
    simp
  · subst k
    rw [pow_succ, pow_mul]
    simp

theorem black_bit_law (L s : ℕ) (t : ℝ) :
    eventMarginal (bernoulliVectorWeight t L) (fun z => blackBit s (bitCount z)) =
      (1-(-1:ℝ)^s*(1-2*t)^L)/2 := by
  let w := bernoulliVectorWeight t L
  have hp : mean w (fun z => (-1:ℝ)^(bitCount z)) = (1-2*t)^L := by
    have h := Families.ThreeTwo.parity_bits (univ : Finset (Fin L)) t
    simpa [w, bitCount] using h
  calc
    _ = ∑ z, w z * ((1-(-1:ℝ)^s*(-1:ℝ)^(bitCount z))/2) := by
      apply sum_congr rfl
      intro z _
      rw [← pow_add, phaseSign]
      by_cases h : (s+bitCount z)%2=1 <;> simp [blackBit,h,w]
    _ = ((∑ z, w z)-(-1:ℝ)^s*mean w (fun z => (-1:ℝ)^(bitCount z)))/2 := by
      unfold mean
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [hp, show (∑ z, w z) = 1 from bernoulliVectorWeight_sum t L]

private theorem event_complement {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ a, w a = 1)
    (e : α → Bool) :
    eventMarginal w (fun x => !(e x)) = 1 - eventMarginal w e := by
  have h : eventMarginal w (fun x => !(e x)) + eventMarginal w e = ∑ x, w x := by
    unfold eventMarginal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases he : e x <;> simp [he]
  linarith

theorem black_mem (n h s : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    black n h s t ∈ Set.Icc 0 1 := by
  unfold black
  rw [← black_bit_law]
  let L := lengthAt n h s
  let w := bernoulliVectorWeight t L
  have hp : ∀ z, 0 ≤ w z := bernoulliVectorWeight_nonneg t ht L
  change eventMarginal w (fun z => blackBit s (bitCount z)) ∈ Set.Icc 0 1
  constructor
  · apply sum_nonneg
    intro z _
    split
    · exact hp z
    · exact le_rfl
  · calc
      _ ≤ ∑ z, w z := by
        apply sum_le_sum
        intro z _
        split
        · exact le_rfl
        · exact hp z
      _ = 1 := bernoulliVectorWeight_sum _ _

private theorem physical_hit_colour (r o y s k : ℕ) (hs : s ≠ o) :
    pivotArcHit (2*r+1) 2 o 1 y s k =
      if (o+y)%2=0 then blackBit s k else !(blackBit s k) := by
  have p1 : (s+(2*r+1)*k)%2 = (s+k)%2 := by
    rw [show s+(2*r+1)*k = 2*(r*k)+(s+k) by ring]
    omega
  have p2 : (o+(2*r+1)*y+(2*r+1))%2 = (o+y+1)%2 := by
    rw [show o+(2*r+1)*y+(2*r+1) = 2*(r*y+r)+(o+y+1) by ring]
    omega
  simp only [pivotArcHit, pivotArcSites, range_one, image_singleton, mem_singleton, Nat.zero_add,
    Nat.mul_one, and_iff_right hs, p1, p2, blackBit]
  by_cases ho : (o+y)%2=0
  · rw [ite_eq_left ho, show (o+y+1)%2=1 by omega]
  · rw [ite_eq_right ho, show (o+y+1)%2=0 by omega]
    by_cases hp : (s+k)%2=1
    · simp [hp]
    · simp [show (s+k)%2=0 by omega]

theorem physicalHit_odd_two {n : ℕ} (r : ℕ) (i : Fin n) (t : ℝ) (y : ℕ) (j : Fin (2*r)) :
    let h := 2*r+1
    let o := ((positionChainEquiv n h (Nat.succ_pos _) i).1)
    physicalHitProbability 2 1 i t y j =
      if (o.val+y)%2=0 then black n h (o.succAbove j).val t
      else 1-black n h (o.succAbove j).val t := by
  let h := 2*r+1
  let o := (positionChainEquiv n h (Nat.succ_pos _) i).1
  let s := o.succAbove j
  let L := lengthAt n h s.val
  have ne : s.val ≠ o.val := fun e => Fin.succAbove_ne o j (Fin.ext e)
  change eventMarginal (bernoulliVectorWeight t L)
    (fun z => pivotArcHit (2*r+1) 2 o.val 1 y s.val (bitCount z)) =
      if (o.val+y)%2=0 then black n h s.val t else 1-black n h s.val t
  simp_rw [physical_hit_colour r o.val y s.val _ ne]
  by_cases he : (o.val+y)%2=0
  · simp only [he, ite_true]
    exact black_bit_law L s.val t
  · simp only [he, ite_false]
    rw [event_complement _ (bernoulliVectorWeight_sum _ _), black_bit_law]
    rfl

private def flip (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun z := fun j => !(z j)
  invFun z := fun j => !(z j)
  left_inv z := by funext j; exact Bool.not_not _
  right_inv z := by funext j; exact Bool.not_not _

private theorem bitCount_flip (m : ℕ) (z : Fin m → Bool) :
    bitCount ((flip m) z) + bitCount z = m := by
  unfold bitCount
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j : Fin m, 1 := by
      apply sum_congr rfl
      intro j _
      change (if !(z j) then 1 else 0) + (if z j then 1 else 0) = 1
      cases z j <;> rfl
    _ = _ := by simp

theorem complement_absolute (r : ℕ) (p : Fin (2*r) → ℝ) :
    mean (productWeight (fun j => bernoulliWeight (1-p j)))
      (fun z => |(bitCount z : ℝ)-r|) =
    mean (productWeight (fun j => bernoulliWeight (p j)))
      (fun z => |(bitCount z : ℝ)-r|) := by
  unfold mean
  let G (z : Fin (2*r) → Bool) := productWeight (fun j => bernoulliWeight (1-p j)) z *
    |(bitCount z:ℝ)-r|
  change (∑ z, G z) = _
  rw [← (flip (2*r)).sum_comp G]
  apply sum_congr rfl
  intro z _
  have w : productWeight (fun j => bernoulliWeight (1-p j)) ((flip (2*r)) z) =
      productWeight (fun j => bernoulliWeight (p j)) z := by
    apply prod_congr rfl
    intro j _
    change bernoulliWeight (1-p j) (!(z j)) = bernoulliWeight (p j) (z j)
    cases hx : z j <;> simp [bernoulliWeight]
  have hc : (bitCount ((flip (2*r)) z):ℝ) + bitCount z = 2*(r:ℝ) := by
    exact_mod_cast bitCount_flip (2*r) z
  unfold G
  rw [w, show (bitCount ((flip (2*r)) z):ℝ)-r = -((bitCount z:ℝ)-r) by linarith, abs_neg]

/-- For odd h, the unique nonzero physical width is a fixed-colour count on all
nonowners. Changing the owner's endpoint merely complements every nonowner bit. -/
theorem physicalArcAtThreshold_odd_two {n : ℕ} (r : ℕ) (i : Fin n) (t : ℝ) :
    let h := 2*r+1
    let o := (positionChainEquiv n h (Nat.succ_pos _) i).1
    physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|) =
      mean (productWeight (fun j : Fin (2*r) => bernoulliWeight (black n h (o.succAbove j).val t)))
        (fun z => |(bitCount z : ℝ)-r|) := by
  let h := 2*r+1
  let c := positionChainEquiv n h (Nat.succ_pos _) i
  let p (j : Fin (2*r)) := black n h (c.1.succAbove j).val t
  let M := mean (productWeight (fun j => bernoulliWeight (p j))) (fun z => |(bitCount z:ℝ)-r|)
  let w := sourceCoordinateWeight h (n/h) (n%h) t c.1
  change mean w (fun a => mean (productWeight (fun j : Fin (2*r) =>
    bernoulliWeight (physicalHitProbability 2 1 i t (ownerBitCount c.2 a) j)))
      (fun z => |(bitCount z:ℝ)-r|)) = M
  have each (y : ℕ) : mean (productWeight (fun j : Fin (2*r) =>
      bernoulliWeight (physicalHitProbability 2 1 i t y j))) (fun z => |(bitCount z:ℝ)-r|) = M := by
    simp_rw [physicalHit_odd_two r i t y]
    change mean (productWeight (fun j : Fin (2*r) => bernoulliWeight
      (if (c.1.val+y)%2=0 then p j else 1-p j))) (fun z => |(bitCount z:ℝ)-r|) = M
    by_cases hy : (c.1.val+y)%2=0
    · simp only [ite_eq_left hy]
      rfl
    · simp only [ite_eq_right hy]
      exact complement_absolute r p
  simp_rw [each]
  exact mean_const w (sourceCoordinateWeight_sum _ _ _ _ c.1) M

theorem sum_slots_by_owner (n h : ℕ) (hh : 0<h) (F : Fin h → ℝ) :
    (∑ i : Fin n, F ((positionChainEquiv n h hh i).1)) =
      ∑ s : Fin h, (lengthAt n h s.val : ℝ)*F s := by
  calc
    _ = ∑ z : ChainCoordinate n h, F z.1 := (positionChainEquiv n h hh).sum_comp _
    _ = _ := by unfold ChainCoordinate; rw [Fintype.sum_sigma]; simp [lengthAt,nsmul_eq_mul]

theorem physical_arc_sum (n r : ℕ) (t : ℝ) :
    (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)) =
      ∑ o : Fin (2*r+1), (lengthAt n (2*r+1) o.val : ℝ)*
        mean (productWeight (fun j : Fin (2*r) =>
          bernoulliWeight (black n (2*r+1) (o.succAbove j).val t))) (fun z => |(bitCount z:ℝ)-r|) := by
  simp_rw [physicalArcAtThreshold_odd_two]
  exact sum_slots_by_owner n (2*r+1) (Nat.succ_pos _) (fun o =>
    mean (productWeight (fun j : Fin (2*r) =>
      bernoulliWeight (black n (2*r+1) (o.succAbove j).val t))) (fun z => |(bitCount z:ℝ)-r|))

theorem fair_reference_odd_two (r : ℕ) :
    referenceArc (2*r+1) 2 1 = mean (productWeight
      (fun _ : Fin (2*r) => bernoulliWeight (1/2 : ℝ))) (fun z => |(bitCount z:ℝ)-r|) := by
  unfold referenceArc
  rw [show 2*r+1-1=2*r by omega, show (2*r+1)*1/2=r by omega]
  rfl

theorem adjacent_lengths (n h s : ℕ) (hs : s+1 < n%h ↔ s < n%h) :
    lengthAt n h (s+1) = lengthAt n h s := by
  unfold lengthAt sourceTrialLength
  simp only [hs]

theorem adjacent_black (n h s : ℕ) (t : ℝ) (hs : s+1 < n%h ↔ s < n%h) :
    black n h (s+1) t = 1-black n h s t := by
  simp only [black, pow_succ, adjacent_lengths n h s hs]
  ring

theorem sum_lengths (n h : ℕ) (hh : 0<h) : ∑ s : Fin h, lengthAt n h s.val = n := by
  have he := (Fintype.card_congr (positionChainEquiv n h hh)).symm
  simpa only [ChainCoordinate, Fintype.card_sigma, Fintype.card_fin, lengthAt] using he

theorem physical_arc_continuous {n : ℕ} (r : ℕ) (i : Fin n) :
    Continuous (fun t : ℝ => physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)) := by
  simp_rw [← physicalArc_threshold_law]
  unfold mean bernoulliVectorWeight
  simp_rw [bernoulli_product_weight_eq]
  fun_prop

/-- Transfer a simultaneous physical comparison at each threshold through integration to
the last ordinary insertion pass on the uniform input. -/
theorem actual_last_le_of_physical_arc_sum (n r : ℕ)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)) ≤
        n*referenceArc (2*r+1) 2 1) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) ≤ n*psi (2*r+1) 2 := by
  let arc (i : Fin n) (t : ℝ) := physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)
  have cont (i : Fin n) : Continuous (arc i) := physical_arc_continuous r i
  have integrated : (∑ i : Fin n, observedArc (2*r+1) 2 1 i) = ∫ t : ℝ in 0..1, ∑ i, arc i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable 0 1)]
    apply sum_congr rfl
    intro i _
    unfold observedArc
    rw [show (2*r+1)*1/2=r by omega]
    exact uniform_arc_physical_integral (2*r) 2 1 i (fun k => |(k:ℝ)-r|)
  have csum : Continuous (fun t => ∑ i, arc i t) := by fun_prop
  have U := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
    zero_le_one (csum.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1 :
      IntervalIntegrable (fun _ : ℝ => n*referenceArc (2*r+1) 2 1) MeasureTheory.volume 0 1) ht
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ← integrated] at U
  have odd : Nat.Coprime (2*r+1) 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have e := two_mul_lastCost_error (n := n) (h := 2*r+1) (g := 2) (by omega) (by decide) odd
  have widths : (range 2).erase 0 = {1} := by decide
  simp only [widths, sum_singleton, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  linarith

end Shellsort.JK.Certified.Parity
end
