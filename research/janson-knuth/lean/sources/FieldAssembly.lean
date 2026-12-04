import OwnerRate

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

/-- Finite same-class and cross-class field estimates, already normalized by
sqrt H. The single free width is retained for same-class row averaging. -/
theorem tags_from_class_fields {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (cop : H.Coprime G) {t : ℝ} (ht : t∈Set.Icc 0 1) (lam : ℝ) (E : ℕ → ℝ) (D : ℝ)
    (same : ∀ ell<G, ∀ r≤H, ∀ (o : Fin H) y,
      |sameArcMean H G (n/(d*H)) r ell o y t-targetClassKernel 0 lam t ((ell:ℝ)/G)|≤E ell)
    (other : 1<d → ∀ a≤H, ∀ b≤H, |(a:ℝ)-b|≤1 → ∀ j<G, ∀ k<G, ∀ carry : ℝ, |carry|≤1 →
      |phasePairAbs H G j k (n/(d*H)) a b t carry/sqrt H-
        2/sqrt π*sqrt (lam*v t+W (lam*v t))|≤D) :
    tagError n d H G lam t ≤ (∑ ell ∈ range G,E ell)/(G:ℝ)+
      ((d:ℝ)-1)*(ownerError H G (n/(d*H))+D) := by
  let Z := ownerError H G (n/(d*H))+D
  let f := fun ell (i : Fin n) (c : Fin d) =>
    |targetClassPhaseMean n d H G ell c.val i t-targetClassKernel c.val lam t ((ell:ℝ)/G)|
  have one (ell : ℕ) (el : ell<G) (i : Fin n) (c : Fin d) :
      f ell i c ≤ if c.val=0 then E ell else Z := by
    split
    next eq =>
      dsimp only [f]; rw [eq]
      exact same_tag_error dp hp gp cop el i ht _ _ (same ell el)
    next nz =>
      dsimp only [f]
      rw [show targetClassKernel c.val lam t ((ell:ℝ)/G)=
        2/sqrt π*sqrt (lam*v t+W (lam*v t)) by simp only [targetClassKernel,ite_eq_right nz]]
      exact cross_tag_error dp hp gp cop ell i c nz ht _ _ (other (by have := c.isLt; omega))
  have row (ell : ℕ) (el : ell<G) (i : Fin n) : (∑ c,f ell i c) ≤ E ell+((d:ℝ)-1)*Z := by
    apply (sum_le_sum (fun c _ => one ell el i c)).trans_eq
    cases d with
    | zero => omega
    | succ d => simp [Fin.sum_univ_succ,nsmul_eq_mul]
  have rowTotal (ell : ℕ) (el : ell<G) : (∑ i, ∑ c,f ell i c)/(n:ℝ) ≤ E ell+((d:ℝ)-1)*Z := by
    apply (div_le_iff₀ (by exact_mod_cast np : 0<(n:ℝ))).mpr
    apply (sum_le_sum (fun i _ => row ell el i)).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun ell he => rowTotal ell (mem_range.mp he))) (Nat.cast_nonneg G)).trans_eq
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_div]
  have g0 : (G:ℝ)≠0 := by exact_mod_cast gp.ne'
  field_simp
  ring

/-- A local finite-field input averaged on the actual width mesh suffices
for the final insertion mean at all positive sizes and all positive fixed gcds. -/
theorem last_error_from_class_fields {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (cop : H.Coprime G) {lam C : ℝ} (hl : 0≤lam) (C0 : 0≤C)
    (E : ℝ → ℕ → ℝ) (D : ℝ → ℝ)
    (same : ∀ t ∈ Set.Ioo 0 1, ∀ ell<G, ∀ r≤H, ∀ (o : Fin H) y,
      |sameArcMean H G (n/(d*H)) r ell o y t-targetClassKernel 0 lam t ((ell:ℝ)/G)|≤E t ell)
    (other : ∀ t ∈ Set.Ioo 0 1, 1<d → ∀ a≤H, ∀ b≤H, |(a:ℝ)-b|≤1 → ∀ j<G, ∀ k<G, ∀ carry : ℝ, |carry|≤1 →
      |phasePairAbs H G j k (n/(d*H)) a b t carry/sqrt H-
        2/sqrt π*sqrt (lam*v t+W (lam*v t))|≤D t)
    (bounds : ∀ t ∈ Set.Ioo 0 1, (∑ ell ∈ range G,E t ell)/(G:ℝ)+
      ((d:ℝ)-1)*(ownerError H G (n/(d*H))+D t)≤C/sqrt (v t)) :
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost
        (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H) -
        (J lam+((d:ℝ)-1)*L lam)| ≤ 2*C+1/(sqrt (2*π)*(G:ℝ)) := by
  apply last_error_from_tags np dp hp gp cop hl C0
  intro t ht
  exact (tags_from_class_fields np dp hp gp cop ⟨ht.1.le,ht.2.le⟩ lam _ _
    (same t ht) (other t ht)).trans (bounds t ht)

end Shellsort.F09.Rate
end