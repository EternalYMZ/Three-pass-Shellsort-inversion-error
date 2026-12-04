import JKSign.Physical
import SharpReward

/-! The width-one arc for three labelled sources. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families.ThreeTwo

def otherSlots (n o : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j => j.val%3 ≠ o)
def sign (o : ℕ) : ℝ := if o=1 then 1 else -1

/-- Uniform threshold bits on any subset have the indicated parity transform. -/
theorem parity_bits {n : ℕ} (S : Finset (Fin n)) (t : ℝ) :
    mean (bernoulliVectorWeight t n)
      (fun z => (-1:ℝ)^(S.filter (fun j => z j=true)).card) = (1-2*t)^S.card := by
  classical
  let f := fun (j : Fin n) (b : Bool) => if j ∈ S ∧ b=true then (-1:ℝ) else 1
  have factor (z : Fin n → Bool) : (∏ j, f j (z j)) = (-1:ℝ)^(S.filter (fun j => z j=true)).card := by
    let U := S.filter (fun j => z j=true)
    have pt (j : Fin n) : f j (z j) = if j∈U then (-1:ℝ) else 1 := by simp [f,U]
    simp_rw [pt]
    rw [← Finset.prod_filter]
    have hU : (Finset.univ.filter (fun i => i∈U)) = U := by ext i; simp
    rw [hU, Finset.prod_const]
  have local_mean (j : Fin n) : mean (bernoulliWeight t) (f j) = if j∈S then 1-2*t else 1 := by
    by_cases hj : j∈S <;> simp [mean, f, bernoulliWeight, hj]; ring
  rw [show (fun z => (-1:ℝ)^(S.filter (fun j => z j=true)).card) =
        fun z => ∏ j, f j (z j) from funext fun z => (factor z).symm]
  unfold bernoulliVectorWeight
  rw [productWeight_mean_product]
  simp_rw [local_mean]
  rw [← Finset.prod_filter]; simp

private theorem card_other {n : ℕ} (B : Finset (Fin n)) (o a b : ℕ)
    (hab : a ≠ b) (cover : ∀ j : Fin n, j.val%3 ≠ o ↔ j.val%3=a ∨ j.val%3=b) :
    (B ∩ otherSlots n o).card = chainLowerCount B 3 a + chainLowerCount B 3 b := by
  classical
  let A := B.filter (fun j => j.val%3=a)
  let C := B.filter (fun j => j.val%3=b)
  have he : B ∩ otherSlots n o = A ∪ C := by
    ext j
    simp only [Finset.mem_inter, otherSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, A, C, cover]
    tauto
  have hd : Disjoint A C := Finset.disjoint_left.mpr (by
    intro j hj hk
    exact hab ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2))
  rw [he, Finset.card_union_of_disjoint hd]
  rfl

private theorem raw_three (o : Fin 3) (c : ℕ → ℕ) :
    2 * |(bitCount (fun s : Fin 3 => pivotArcHit 3 2 o.val 1 (c o.val) s.val (c s.val)) : ℝ)-1| - 1 =
    sign o.val * (if o.val=0 then (-1:ℝ)^(c 1+c 2)
      else if o.val=1 then (-1:ℝ)^(c 0+c 2) else (-1:ℝ)^(c 0+c 1)) := by
  have mod_sign (u : ℕ) : (-1:ℝ)^u = if u%2=0 then 1 else -1 := by
    rcases Nat.even_or_odd u with ⟨j,hj⟩ | ⟨j,hj⟩
    · subst u
      rw [← two_mul, pow_mul]
      simp
    · subst u
      rw [pow_succ, pow_mul]
      simp
  have even_or_one (j : ℕ) : c j%2=0 ∨ c j%2=1 := by omega
  fin_cases o <;>
    simp only [sign, mod_sign, bitCount, Fin.sum_univ_three, pivotArcHit, pivotArcSites,
      Finset.range_one, Finset.image_singleton, Finset.mem_singleton, Fin.isValue,
      Fin.val_zero, Fin.val_one, decide_eq_true_eq] <;>
    obtain h0|h0 := even_or_one 0 <;> obtain h1|h1 := even_or_one 1 <;> obtain h2|h2 := even_or_one 2 <;>
    simp [Nat.add_mod, Nat.mul_mod, h0, h1, h2] <;> norm_num

/-- Every other label has one vote in the parity sign. The owner bits disappear. -/
theorem physical_parity {n : ℕ} (i : Fin n) (B : Finset (Fin n)) :
    2 * |(taggedSubsetArcCount 3 2 1 i B : ℝ)-1| - 1 =
      sign (i.val%3) * (-1:ℝ)^((B ∩ otherSlots n (i.val%3)).card) := by
  let o : Fin 3 := ⟨i.val%3, Nat.mod_lt _ (by decide)⟩
  have he := raw_three o (chainLowerCount B 3)
  change 2 * |(taggedSubsetArcCount 3 2 1 i B : ℝ)-1| - 1 = sign o.val * (-1:ℝ)^_
  change 2 * |(taggedSubsetArcCount 3 2 1 i B : ℝ)-1| - 1 = _ at he
  rw [he]
  have ho := o.isLt
  rcases (show o.val=0 ∨ o.val=1 ∨ o.val=2 by omega) with hz | hz | hz
  · rw [show i.val%3=0 from hz, hz, card_other B 0 1 2 (by decide) (by intro j; omega)]
    norm_num
  · rw [show i.val%3=1 from hz, hz, card_other B 1 0 2 (by decide) (by intro j; omega)]
    norm_num
  · rw [show i.val%3=2 from hz, hz, card_other B 2 0 1 (by decide) (by intro j; omega)]
    norm_num

theorem full_bits_inter {n : ℕ} (i : Fin n) (z : Fin n → Bool) :
    fullBitsSubset i z ∩ otherSlots n (i.val%3) =
      (otherSlots n (i.val%3)).filter (fun j => z j=true) := by
  ext j
  simp only [Finset.mem_inter, mem_fullBitsSubset, otherSlots, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hj : j=i <;> simp [hj]; tauto

end Shellsort.JK.Families.ThreeTwo

