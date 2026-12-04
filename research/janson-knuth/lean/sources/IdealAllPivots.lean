import IdealGridConvex

noncomputable section
namespace Shellsort.JK
open Finset MeasureTheory
open scoped BigOperators

private theorem shortfall_integrable {h : ℕ} (a : Fin h→ℝ) (v : ℝ) (k : ℕ) :
    IntegrableOn (fun x => ((k-labelledArcCount a x v:ℕ):ℝ)) (Set.Ico (0:ℝ) 1) := by
  have hit (i : Fin h) (c : ℝ) : Measurable (fun x : ℝ => if x<a i+c ∧ a i+c≤x+v then (1:ℕ) else 0) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_lt measurable_id' measurable_const).inter (measurableSet_le measurable_const (measurable_id'.add measurable_const))
  have count : Measurable (fun x => labelledArcCount a x v) := by
    unfold labelledArcCount
    apply Finset.measurable_sum
    intro i _
    have e := (hit i 0).add (hit i 1)
    change Measurable (fun x : ℝ => (if x<a i+0 ∧ a i+0≤x+v then (1:ℕ) else 0)+(if x<a i+1 ∧ a i+1≤x+v then (1:ℕ) else 0)) at e
    simpa only [add_zero] using e
  have meas : Measurable (fun x => ((k-labelledArcCount a x v:ℕ):ℝ)) :=
    (measurable_of_countable (fun z : ℕ => ((k-z:ℕ):ℝ))).comp count
  apply (integrableOn_const (C:=(k:ℝ)) (by simp : volume (Set.Ico (0:ℝ) 1)≠⊤)).mono' meas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sub_le k _

/-- Expected continuous pivot score of a finite, independently perturbed
regular polygon, aggregated over all labelled pivots. For integer/g shifts,
coprimality supplies the required separation even for atomic laws. -/
theorem regular_all_pivots_bound {h g : ℕ} (hh : 0<h) (hg : 0<g) (hc : h.Coprime g)
    {α : Type*} [Fintype α] (w : α→ℝ) (pos : ∀ a,0≤w a) (norm : ∑ a,w a=1) (D : α→ℕ) :
    let W := productWeight (fun _ : Fin h => w)
    let a := fun (z : Fin h→α) (i : Fin h) => regularPoint i ((D (z i):ℝ)/g)
    mean W (fun z => ∑ i, ∫ p in Set.Ico (0:ℝ) 1,
        |(labelledArcCount (a z) (a z i) p:ℝ)-(⌊(h:ℝ)*p⌋:ℝ)|) ≤
      2*∑ j : Fin (h-1), mean (bernoulliVectorWeight (Spacing.regularDistance h j) h)
        (fun z => ((j.val+1-bitCount z:ℕ):ℝ)) := by
  let W := productWeight (fun _ : Fin h => w)
  let a := fun (z : Fin h→α) (i : Fin h) => regularPoint i ((D (z i):ℝ)/g)
  let C := fun (j : Fin (h-1)) (z : Fin h→α) (x : ℝ) =>
    ((j.val+1-labelledArcCount (a z) x (Spacing.regularDistance h j):ℕ):ℝ)
  let R := fun (j : Fin (h-1)) => mean (bernoulliVectorWeight (Spacing.regularDistance h j) h)
      (fun z => ((j.val+1-bitCount z:ℕ):ℝ))
  have labels (z : Fin h→α) := labelled_configuration_unanchored hh (a z)
    (regular_integer_points_injective hh hg hc (fun i => D (z i)))
    (fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
  apply (congrArg (mean W) (funext labels)).le.trans
  change mean W (fun z => 2*∑ j, ∫ x in Set.Ico (0:ℝ) 1, C j z x) ≤ 2*∑ j, R j
  rw [phaseMean_scale,prefix_mean_finset_sum]
  apply mul_le_mul_of_nonneg_left (sum_le_sum _) (by norm_num)
  intro j _
  have int (z) : IntegrableOn (C j z) (Set.Ico (0:ℝ) 1) := shortfall_integrable _ _ _
  have swap : mean W (fun z => ∫ x in Set.Ico (0:ℝ) 1,C j z x) =
      ∫ x in Set.Ico (0:ℝ) 1, mean W (fun z => C j z x) := by
    unfold mean
    rw [integral_finsetSum _ (fun z _ => (int z).const_mul (W z))]
    simp only [integral_const_mul]
  rw [swap]
  have point (x : ℝ) (hx : x∈Set.Ico 0 1) : mean W (fun z => C j z x) ≤ R j := by
    simpa only [W,C,R,a,Spacing.regularDistance,Nat.cast_add_one] using
      regular_shortfall hh w pos norm (fun u => (D u:ℝ)/g) (j.val+1) (by omega) x hx
  have intW : IntegrableOn (fun x => mean W (fun z => C j z x)) (Set.Ico (0:ℝ) 1) :=
    integrable_finsetSum _ (fun z _ => (int z).const_mul (W z))
  have upper := setIntegral_mono_on intW (integrableOn_const (C:=R j) (by simp)) measurableSet_Ico point
  simpa using upper

end Shellsort.JK
