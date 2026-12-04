import PhysicalLowInterpolation
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Shellsort.JK.Mode
open scoped BigOperators

def countProduct {H : ℕ} (L : Fin H → ℕ) (p : Fin H → ℝ) (F : (Fin H → ℕ) → ℝ) : ℝ :=
  mean (productWeight (fun i => bernoulliVectorWeight (p i) (L i)))
    (fun xs => F (fun i => bitCount (xs i)))

theorem countProduct_succ {H : ℕ} (L : Fin (H+1) → ℕ) (p : Fin (H+1) → ℝ)
    (F : (Fin (H+1) → ℕ) → ℝ) :
    countProduct L p F=binLaw (L 0) (p 0) (fun k =>
      countProduct (fun i => L i.succ) (fun i => p i.succ) (fun xs => F (Fin.cons k xs))) := by
  unfold countProduct binLaw countLaw mean
  rw [←(Fin.consEquiv (fun i => Fin (L i) → Bool)).sum_comp]
  simp only [Fin.consEquiv_apply,Fintype.sum_prod_type,productWeight,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Finset.mul_sum,mul_assoc]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro xs _
  congr 2
  apply congrArg F
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

private theorem law_unit {L : ℕ} {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) :
    (∀ x : Fin L → Bool, 0≤bernoulliVectorWeight p L x) ∧ ∑ x,bernoulliVectorWeight p L x=1 := by
  have non (b : Bool) : 0≤bernoulliWeight p b := by cases b <;> simp [bernoulliWeight,hp.1,sub_nonneg.mpr hp.2]
  refine ⟨fun x => ?_,productWeight_sum _ (fun _ => bernoulliWeight_sum _)⟩
  change 0≤∏ i,bernoulliWeight p (x i)
  exact prod_nonneg (fun i _ => non (x i))

theorem countProduct_range {H : ℕ} (L : Fin H → ℕ) (p : Fin H → ℝ)
    (ok : ∀ j,p j∈Set.Icc 0 1) (F : (Fin H → ℕ) → ℝ) {B : ℝ}
    (hw : ∀ v,F v∈Set.Icc 0 B) : countProduct L p F∈Set.Icc 0 B := by
  let w := productWeight fun i => bernoulliVectorWeight (p i) (L i)
  have norm : ∑ x,w x=1 := productWeight_sum _ (fun j => (law_unit (L:=L j) (ok j)).2)
  have wp (x) : 0≤w x := prod_nonneg (fun j _ => (law_unit (L:=L j) (ok j)).1 _)
  constructor
  · exact sum_nonneg (fun x _ => mul_nonneg (wp x) (hw _).1)
  · calc
      _ ≤ ∑ x,w x*B := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hw _).2 (wp x))
      _ = B := by rw [←sum_mul,norm,one_mul]

theorem binLaw_distance {L : ℕ} {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) (f h : ℕ → ℝ) {B : ℝ}
    (bound : ∀ j,|f j-h j|≤B) : |binLaw L p f-binLaw L p h|≤B := by
  let w := bernoulliVectorWeight p L
  have norm := (law_unit (L:=L) hp).2
  have pos := (law_unit (L:=L) hp).1
  change |(∑ x,w x*f (bitCount x)) - ∑ x,w x*h (bitCount x)|≤B
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ x,|w x*f (bitCount x)-w x*h (bitCount x)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ x,w x*B := sum_le_sum (fun x _ => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (pos x)]
      exact mul_le_mul_of_nonneg_left (bound _) (pos x))
    _ = B := by rw [←sum_mul]; change (∑ x,bernoulliVectorWeight p L x)*B=B; rw [norm,one_mul]

/-- Independent source replacements add their individual errors even for
payoffs of all coordinates and for distinct trial counts in the two laws. -/
theorem countProduct_distance {H : ℕ} (L M : Fin H → ℕ) (p q : Fin H → ℝ)
    (pok : ∀ i,p i∈Set.Icc 0 1) (qok : ∀ i,q i∈Set.Icc 0 1)
    {B : ℝ} (err : Fin H → ℝ)
    (hsource : ∀ i (f : ℕ → ℝ), (∀ k,f k∈Set.Icc 0 B) →
      |binLaw (L i) (p i) f - binLaw (M i) (q i) f| ≤ err i)
    (F : (Fin H → ℕ) → ℝ) (hw : ∀ v,F v∈Set.Icc 0 B) :
    |countProduct L p F-countProduct M q F|≤∑ i,err i := by
  induction H with
  | zero =>
    simp [countProduct,mean,productWeight]
    exact sub_eq_zero.mpr (congrArg F (Subsingleton.elim _ _))
  | succ h ih =>
    rw [countProduct_succ,countProduct_succ,Fin.sum_univ_succ]
    let f (k : ℕ) := countProduct (fun i => L i.succ) (fun i => p i.succ) (fun xs => F (Fin.cons k xs))
    let v (k : ℕ) := countProduct (fun i => M i.succ) (fun i => q i.succ) (fun xs => F (Fin.cons k xs))
    have vunit (k) : v k∈Set.Icc 0 B :=
      countProduct_range _ _ (fun i => qok i.succ) _ (fun _ => hw _)
    have fd (k) : |f k-v k|≤∑ i : Fin h, err i.succ :=
      ih _ _ _ _ (fun i => pok i.succ) (fun i => qok i.succ) _ (fun i => hsource i.succ) _ (fun _ => hw _)
    change |binLaw (L 0) (p 0) f - binLaw (M 0) (q 0) v|≤_
    have e := abs_add_le (binLaw (L 0) (p 0) f-binLaw (L 0) (p 0) v) (binLaw (L 0) (p 0) v-binLaw (M 0) (q 0) v)
    rw [sub_add_sub_cancel] at e
    linarith only [e,binLaw_distance (L:=L 0) (pok 0) f v fd,hsource 0 v vunit]

end Shellsort.JK.Spectrum
end