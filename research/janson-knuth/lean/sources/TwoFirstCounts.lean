import HalfArc

/-! Independent binomial counts on the two real ragged sources, with the owner slot deleted. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Certified.TwoFirst
open Finset

abbrev sourceSize (n s : ℕ) := sourceTrialLength (n/2) (n%2) s

def actualSourceCount {n : ℕ} (i : Fin n) (s : Fin 2)
    (z : Fin (sourceSize n s.val) → Bool) : ℕ :=
  ∑ v, if (positionChainEquiv n 2 (by decide)).symm ⟨s,v⟩ ≠ i ∧ z v=true then 1 else 0

theorem owner_countAverage (L : ℕ) (o : Fin L) (t : ℝ) (F : ℕ → ℝ) :
    mean (bernoulliVectorWeight t L) (fun z => F (ownerBitCount o z)) =
      F09Second.countAverage (L-1) t F := by
  cases L with
  | zero => exact o.elim0
  | succ L =>
    have W (b : Bool) (z : Fin L → Bool) : bernoulliVectorWeight t (L+1) (o.insertNth b z) =
        bernoulliWeight t b * bernoulliVectorWeight t L z := by
      unfold bernoulliVectorWeight productWeight
      rw [Fin.prod_univ_succAbove _ o]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have C (b : Bool) (z : Fin L → Bool) : ownerBitCount o (o.insertNth b z) = bitCount z := by
      unfold ownerBitCount bitCount
      rw [Fin.sum_univ_succAbove _ o]
      simp [Fin.succAbove_ne]
    calc
      _ = (∑ b : Bool, bernoulliWeight t b) * F09Second.countAverage L t F := by
        unfold F09Second.countAverage mean
        rw [← (Fin.insertNthEquiv (fun _ : Fin (L+1) => Bool) o).sum_comp
          (fun z => bernoulliVectorWeight t (L+1) z * F (ownerBitCount o z))]
        simp only [Fintype.sum_prod_type, Fin.insertNthEquiv_apply, W, C, mul_assoc,
          ← mul_sum, sum_mul]
      _ = _ := by rw [bernoulliWeight_sum,one_mul]; rfl

theorem actualSource_countAverage {n : ℕ} (i : Fin n) (s : Fin 2) (t : ℝ) (F : ℕ → ℝ) :
    mean (bernoulliVectorWeight t (sourceSize n s.val)) (fun z => F (actualSourceCount i s z)) =
      F09Second.countAverage (sourceSize n s.val - (if s.val=i.val%2 then 1 else 0)) t F := by
  let c := positionChainEquiv n 2 (by decide) i
  by_cases hs : s.val=i.val%2
  · have e : s = c.1 := Fin.ext hs
    subst s
    rw [ite_eq_left hs]
    have C (z : Fin (sourceSize n c.1.val) → Bool) : actualSourceCount i c.1 z = ownerBitCount c.2 z := by
      unfold actualSourceCount ownerBitCount
      apply sum_congr rfl
      intro v _
      have ho : (positionChainEquiv n 2 (by decide)).symm ⟨c.1,v⟩ = i ↔ v = c.2 :=
        owner_coordinate_eq_iff (by decide : 0<2) i v
      simp only [ne_eq,ho]
    simp_rw [C]
    exact owner_countAverage _ c.2 t F
  · rw [ite_eq_right hs, Nat.sub_zero]
    have C (z : Fin (sourceSize n s.val) → Bool) : actualSourceCount i s z=bitCount z := by
      unfold actualSourceCount bitCount
      apply sum_congr rfl
      intro v _
      have ne : (positionChainEquiv n 2 (by decide)).symm ⟨s,v⟩ ≠ i := by
        intro e
        have J := congrArg (fun u : Fin n => u.val%2) e
        rw [positionChainEquiv_symm_residue] at J
        exact hs J
      simp [ne]
    simp_rw [C]
    rfl

private theorem two_coordinate_mean {β : Fin 2 → Type*} [∀ s, Fintype (β s)]
    (w : (s : Fin 2) → β s → ℝ) (F : β 0 → β 1 → ℝ) :
    mean (productWeight w) (fun z => F (z 0) (z 1)) =
      mean (w 0) (fun a => mean (w 1) (F a)) := by
  unfold mean productWeight
  simp_rw [Fin.prod_univ_two]
  let V (p : β 0 × β 1) := w 0 p.1*w 1 p.2*F p.1 p.2
  calc
    _ = ∑ p, V p := (piFinTwoEquiv β).sum_comp V
    _ = _ := by simp [V,Fintype.sum_prod_type,mul_sum,mul_assoc]

def pairReward (k o a b : ℕ) : ℝ :=
  circle k (if o=0 then (b:Cycle k)-a else (a:Cycle k)-b-1)

def pairMean (k o L0 L1 : ℕ) (t : ℝ) : ℝ :=
  F09Second.countAverage L0 t (fun a => F09Second.countAverage L1 t (fun b => pairReward k o a b))

def byOwner (n k o : ℕ) (t : ℝ) : ℝ :=
  pairMean k o (sourceSize n 0 - (if 0=o then 1 else 0))
    (sourceSize n 1 - (if 1=o then 1 else 0)) t

theorem slotThreshold_binomial {n : ℕ} (k : ℕ) (i : Fin n) (t : ℝ) :
    slotThreshold 2 (2*k+1) i t = byOwner n k (i.val%2) t := by
  let H (z : (s : Fin 2) → Fin (sourceSize n s.val) → Bool) := pairReward k (i.val%2)
    (actualSourceCount i 0 (z 0)) (actualSourceCount i 1 (z 1))
  have E (z : Fin n → Bool) :
      (pivotReward 2 (2*k+1) i (fullBitsSubset i z) : ℝ) = H (chainBits (by decide : 0<2) z) := by
    rw [pivotReward_circle]
    have a : chainLowerCount (fullBitsSubset i z) 2 0 = actualSourceCount i 0 (chainBits (by decide) z 0) :=
      fullBits_chain_count (by decide : 0<2) i z 0
    have b : chainLowerCount (fullBitsSubset i z) 2 1 = actualSourceCount i 1 (chainBits (by decide) z 1) :=
      fullBits_chain_count (by decide : 0<2) i z 1
    simp only [H,pairReward,displacement,a,b]
  let F (z : {j : Fin n // j ≠ i} → Bool) := (pivotReward 2 (2*k+1) i (subsetOfBits i z) : ℝ)
  change mean _ F = _
  rw [← bernoulli_mean_add_dummy i t F]
  change mean (productWeight (fun _ : Fin n => bernoulliWeight t))
    (fun z => (pivotReward 2 (2*k+1) i (fullBitsSubset i z) : ℝ)) = _
  simp_rw [E]
  rw [fullBits_mean_chainBits n 2 (by decide) t H]
  change mean (productWeight (fun s : Fin 2 => bernoulliVectorWeight t (sourceSize n s.val)))
    (fun z => pairReward k (i.val%2) (actualSourceCount i 0 (z 0)) (actualSourceCount i 1 (z 1))) = _
  rw [two_coordinate_mean (fun s : Fin 2 => bernoulliVectorWeight t (sourceSize n s.val))
    (fun a b => pairReward k (i.val%2) (actualSourceCount i 0 a) (actualSourceCount i 1 b))]
  simp_rw [actualSource_countAverage]
  exact actualSource_countAverage i 0 t (fun x => F09Second.countAverage
    (sourceSize n 1 - (if 1=i.val%2 then 1 else 0)) t (pairReward k (i.val%2) x))

theorem slot_sum_by_owner (n k : ℕ) (t : ℝ) :
    (∑ i : Fin n, slotThreshold 2 (2*k+1) i t) =
      (sourceSize n 0 : ℝ)*byOwner n k 0 t + (sourceSize n 1 : ℝ)*byOwner n k 1 t := by
  simp_rw [slotThreshold_binomial]
  let f (s : Fin 2) := byOwner n k s.val t
  calc
    _ = ∑ q : ChainCoordinate n 2, f q.1 := (positionChainEquiv n 2 (by decide)).sum_comp (fun q => f q.1)
    _ = ∑ s : Fin 2, (sourceSize n s.val : ℝ)*f s := by
      unfold ChainCoordinate
      rw [Fintype.sum_sigma]
      simp [sourceSize, nsmul_eq_mul]
    _ = _ := Fin.sum_univ_two _

end Shellsort.JK.Certified.TwoFirst
end
