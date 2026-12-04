import PhysicalLowSource

noncomputable section
namespace Shellsort.JK
open Finset Spectrum
open scoped BigOperators

/-- Split all source-bit vectors simultaneously into the common trials and
the ragged extras, keeping both product weights and every count. -/
private def splitBitVectors {h : ℕ} (A B : Fin h→ℕ) :
    ((∀ i,Fin (A i)→Bool) × (∀ i,Fin (B i)→Bool)) ≃ (∀ i,Fin (A i+B i)→Bool) where
  toFun z i := Fin.append (z.1 i) (z.2 i)
  invFun z := (fun i j => z i (Fin.castAdd (B i) j),fun i j => z i (Fin.natAdd (A i) j))
  left_inv z := by
    apply Prod.ext <;> funext i j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv z := by
    funext i j
    refine Fin.addCases (fun x => ?_) (fun y => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

private theorem count_append {a b : ℕ} (x : Fin a→Bool) (y : Fin b→Bool) :
    bitCount (Fin.append x y)=bitCount x+bitCount y := by
  unfold bitCount
  rw [Fin.sum_univ_add]; simp only [Fin.append_left,Fin.append_right]

private theorem law_append {a b : ℕ} (t : ℝ) (x : Fin a→Bool) (y : Fin b→Bool) :
    bernoulliVectorWeight t (a+b) (Fin.append x y) =
      bernoulliVectorWeight t a x*bernoulliVectorWeight t b y := by
  unfold bernoulliVectorWeight productWeight
  rw [Fin.prod_univ_add]; simp only [Fin.append_left,Fin.append_right]

/-- Physical binomial counts admit an exact common-base plus extra-trial
law, even when every source length and the chosen test depend on the owner. -/
theorem product_binomial_split {h : ℕ} (A B : Fin h→ℕ) (t : ℝ) (F : (Fin h→ℕ)→ℝ) :
    countProduct (fun i => A i+B i) (fun _ => t) F =
    countProduct A (fun _ => t) (fun x => countProduct B (fun _ => t) (fun y => F (fun i => x i+y i))) := by
  let w := fun i => bernoulliVectorWeight t (A i)
  let v := fun i => bernoulliVectorWeight t (B i)
  let e := splitBitVectors A B
  unfold countProduct mean
  rw [←Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (∏ i,bernoulliVectorWeight t (A i+B i) (Fin.append (x i) (y i)))*
    F (fun i => bitCount (Fin.append (x i) (y i))) = (∏ i,w i (x i))*((∏ i,v i (y i))*_)
  simp only [law_append,count_append,prod_mul_distrib,w,v,mul_assoc]

/-- Exponent after the true owner is deleted, as equal base b plus at most
two trials, for every long/short residue layout including arrays below h. -/
theorem physical_base_extras {n N : ℕ} (i : Fin n) :
    let b := n/(N+1)-1
    ∃ E : Fin (N+1)→ℕ, (∀ s,E s≤2) ∧ ∀ s,exponent N i s=b+E s := by
  let b := n/(N+1)-1
  let L := exponent N i
  have room (s : Fin (N+1)) : b≤L s ∧ L s≤b+2 := by
    dsimp [b,L,exponent,sourceTrialLength]
    split <;> split <;> omega
  change ∃ E : Fin (N+1)→ℕ, (∀ s,E s≤2) ∧ ∀ s,L s=b+E s
  refine ⟨fun s => L s-b,?_,?_⟩
  · intro s; change L s-b≤2; have := room s; omega
  · intro s; change L s=b+(L s-b); have := room s; omega

end Shellsort.JK
