import MarkedFourier

/-! Fourier synthesis on each tagged array state and on the true physical law. -/
noncomputable section
namespace Shellsort.JK.Mode
open Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g]

private theorem one_coordinate_inversion (x y : ZMod g) :
    (∑ k, weight k x * stdAddChar (y*k)) = if x=y then 1 else 0 := by
  have hterm (k : ZMod g) :
      weight k x * stdAddChar (y*k) = weight (x-y) k := by
    unfold weight
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hterm]
  simp only [weight_sum, sub_eq_zero]

/-- Inversion with the positive characters. The factor g^{-n} already
belongs to productCoeff, including the n=0 case. -/
theorem product_fourier_inversion {n : ℕ} (F : (Fin n → ZMod g) → ℂ) (y : Fin n → ZMod g) :
    F y = ∑ k, productCoeff k F * ∏ i, stdAddChar (y i*k i) := by
  classical
  have delta (x : Fin n → ZMod g) :
      (∑ k : Fin n → ZMod g, (∏ i, weight (k i) (x i)) *
        ∏ i, stdAddChar (y i*k i)) = if x=y then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (u : ZMod g) => weight u (x i) * stdAddChar (y i*u))]
    simp_rw [one_coordinate_inversion]
    by_cases he : x=y
    · subst x
      simp
    · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h
        exact he (funext h)
      rw [ite_eq_right he]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  symm
  unfold productCoeff
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ x, F x * (∑ k : Fin n → ZMod g,
        (∏ i, weight (k i) (x i)) * ∏ i, stdAddChar (y i*k i)) := by
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = F y := by simp_rw [delta]; simp

/-- A coordinatewise map of any finite product input law has one positive
characteristic factor per true input coordinate. -/
theorem product_law_fourier {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (w : ∀ i, β i → ℂ) (phase : ∀ i, β i → ZMod g) (F : (Fin n → ZMod g) → ℂ) :
    (∑ a : ∀ i, β i, (∏ i, w i (a i))*F (fun i => phase i (a i))) =
      ∑ k : Fin n → ZMod g, productCoeff k F *
        ∏ i, ∑ a : β i, w i a * stdAddChar (phase i a*k i) := by
  calc
    _ = ∑ a : ∀ i, β i, (∏ i, w i (a i)) *
        ∑ k, productCoeff k F * ∏ i, stdAddChar (phase i (a i)*k i) := by
      apply sum_congr rfl
      intro a _
      rw [← product_fourier_inversion F (fun i => phase i (a i))]
    _ = ∑ k, ∑ a : ∀ i, β i, productCoeff k F *
        ∏ i, (w i (a i)*stdAddChar (phase i (a i)*k i)) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro a _
      rw [prod_mul_distrib]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [← mul_sum, Fintype.prod_sum]

/-- The physical endpoint of the actual lower-key subset in source s. -/
def taggedPhase {n h : ℕ} (B : Finset (Fin n)) (s : Fin h) : ZMod g :=
  ((s.val + h*chainLowerCount B h s.val : ℕ) : ZMod g)

omit [NeZero g] in
/-- Pointwise identification with P01's actual tagged-subset count,
including source deletion at the genuine marked label. -/
theorem markedPayoff_tagged {n N : ℕ} (ell : ℕ) (i : Fin n) (B : Finset (Fin n)) (f : ℕ → ℂ) :
    let h := N+1
    let o : Fin h := ⟨i.val%h, Nat.mod_lt _ (Nat.succ_pos N)⟩
    markedPayoff o (physicalMask (g := g) h ell) f (taggedPhase B) =
      f (taggedSubsetArcCount h g ell i B) := by
  let h := N+1
  let o : Fin h := ⟨i.val%h, Nat.mod_lt _ (Nat.succ_pos N)⟩
  let y := chainLowerCount B h o.val
  let H (s : Fin h) := pivotArcHit h g o.val ell y s.val (chainLowerCount B h s.val)
  change f (bitCount (fun s => physicalMask h ell ((taggedPhase B (o.succAbove s) : ZMod g) -
    taggedPhase B o))) = f (bitCount H)
  congr 1
  have ho : H o = false := by simp [H, pivotArcHit]
  unfold bitCount
  rw [Fin.sum_univ_succAbove (fun j : Fin h => if H j then 1 else (0 : ℕ)) o, ho]
  simp only [Bool.false_eq_true, ite_false, zero_add]
  apply sum_congr rfl
  intro s _
  have hs : (o.succAbove s).val ≠ o.val := fun he => Fin.succAbove_ne o s (Fin.ext he)
  simp only [H, pivotArcHit_eq_physicalMask h o.val ell y (o.succAbove s).val _ hs]
  rfl

/-- Synthesis of the physical threshold cost over true original threshold
bits. Neither the marked law nor the other source lengths are resampled. -/
theorem physicalArcAtThreshold_fourier {n N : ℕ} (ell : ℕ) (i : Fin n) (t : ℝ) (f : ℕ → ℝ) :
    let h := N+1
    let o : Fin h := ⟨i.val%h, Nat.mod_lt _ (Nat.succ_pos N)⟩
    let F := markedPayoff o (physicalMask (g := g) h ell) (fun j => (f j : ℂ))
    (physicalArcAtThreshold N g ell i t f : ℂ) =
      ∑ k : Fin h → ZMod g, productCoeff k F * ∑ z : Fin n → Bool,
        (bernoulliVectorWeight t n z : ℂ) *
          ∏ s, stdAddChar (taggedPhase (fullBitsSubset i z) s * k s) := by
  let h := N+1
  let o : Fin h := ⟨i.val%h, Nat.mod_lt _ (Nat.succ_pos N)⟩
  let F := markedPayoff o (physicalMask (g := g) h ell) (fun j => (f j : ℂ))
  rw [← physicalArc_threshold_law]
  simp only [mean, Complex.ofReal_sum, Complex.ofReal_mul]
  have he (z : Fin n → Bool) : ((f (taggedSubsetArcCount h g ell i (fullBitsSubset i z))) : ℂ) =
      ∑ k, productCoeff k F * ∏ s, stdAddChar (taggedPhase (fullBitsSubset i z) s * k s) :=
    (markedPayoff_tagged (g := g) ell i (fullBitsSubset i z) (fun j => (f j : ℂ))).symm.trans
      (product_fourier_inversion F _)
  change (∑ z : Fin n → Bool, _ * (f (taggedSubsetArcCount h g ell i (fullBitsSubset i z)) : ℂ)) = _
  simp_rw [he, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  ring

end Shellsort.JK.Mode
end

