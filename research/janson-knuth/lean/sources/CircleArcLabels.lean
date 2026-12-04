import CircleConfiguration
import CircleGridBalance
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Shellsort.JK
open Finset MeasureTheory
open scoped BigOperators

/-- Count the labelled points in the clockwise open-left, closed-right arc.
Coordinates and arc start use one fixed turn of the circle. -/
def labelledArcCount {h : ℕ} (a : Fin h → ℝ) (x v : ℝ) : ℕ :=
  ∑ i, ((if x<a i ∧ a i≤x+v then 1 else 0) +
         (if x<a i+1 ∧ a i+1≤x+v then 1 else 0))

theorem arcCount_eq_labelled {h : ℕ} (hh : 0<h) (a : Fin h → ℝ) (ha : StrictMono a)
    (hb : ∀ i, a i∈Set.Ico (0:ℝ) 1) {x v : ℝ} (hx : x∈Set.Ico (0:ℝ) 1) (hv : v≤1) :
    (Circular.ofBlock hh a ha hb).arcCount x v = labelledArcCount a x v := by
  let P := Circular.ofBlock hh a ha hb
  let pred := fun i : ℕ => x<P.pos i ∧ P.pos i≤x+v
  have cap : P.cut (x+v) ≤ 2*h := by
    apply (P.lt_pos_iff (2*h) (x+v)).mp
    rw [P.pos_mul]
    have q := P.base 0 hh
    norm_num
    linarith only [q.1,hx.2,hv]
  have support : (range (P.cut (x+v))).filter pred = (range (2*h)).filter pred := by
    ext i
    simp only [mem_filter,mem_range,pred]
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨a.trans_le cap,b,c⟩
    · rintro ⟨_,b,c⟩; exact ⟨(P.pos_le_iff i _).mp c,b,c⟩
  change P.arcCount x v = _
  rw [P.arcCount_eq_card]
  change ((range (P.cut (x+v))).filter pred).card = _
  rw [support,card_filter,show 2*h=h+h by omega,sum_range_add]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  unfold labelledArcCount
  rw [sum_add_distrib]
  have first (i : Fin h) : P.pos i=a i := Circular.extend_base hh a i
  have second (i : Fin h) : P.pos (h+i)=a i+1 := by rw [add_comm,P.period,first]
  simp only [first,second]

/-- All-pivot geometry for arbitrary input label order, directly in terms of
the two possible lifts of each point. The circle may have a nonzero origin gap. -/
theorem labelled_configuration_unanchored {h : ℕ} (hh : 0<h) (a : Fin h→ℝ)
    (inj : Function.Injective a) (hb : ∀ i, a i∈Set.Ico (0:ℝ) 1) :
    (∑ i, ∫ p in Set.Ico (0:ℝ) 1,
      |(labelledArcCount a (a i) p:ℝ)-(⌊(h:ℝ)*p⌋:ℝ)|) =
      2*∑ j : Fin (h-1), ∫ x in Set.Ico (0:ℝ) 1,
        ((j.val+1-labelledArcCount a x (Spacing.regularDistance h j):ℕ):ℝ) := by
  let σ := Tuple.sort a
  let b := fun i => a (σ i)
  have mono : Monotone b := Tuple.monotone_sort a
  have strict : StrictMono b := mono.strictMono_of_injective (inj.comp σ.injective)
  have range (i) := hb (σ i)
  let P := Circular.ofBlock hh b strict range
  have same (x v : ℝ) : labelledArcCount b x v = labelledArcCount a x v :=
    Equiv.sum_comp σ (fun i => (if x<a i ∧ a i≤x+v then 1 else 0)+(if x<a i+1 ∧ a i+1≤x+v then 1 else 0))
  have eq {x v : ℝ} (hx : x∈Set.Ico (0:ℝ) 1) (hv : v≤1) :
      P.arcCount x v = labelledArcCount a x v := (arcCount_eq_labelled hh b strict range hx hv).trans (same x v)
  have base := Circular.finite_configuration_unanchored hh b strict range
  have left (i : Fin h) : (∫ p in Set.Ico (0:ℝ) 1,
      |(P.arcCount (b i) p:ℝ)-(⌊(h:ℝ)*p⌋:ℝ)|) =
    ∫ p in Set.Ico (0:ℝ) 1, |(labelledArcCount a (b i) p:ℝ)-(⌊(h:ℝ)*p⌋:ℝ)| := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro p hp; dsimp only; rw [eq (x:=b i) (range i) hp.2.le]
  have right (j : Fin (h-1)) : (∫ x in Set.Ico (0:ℝ) 1,
      ((j.val+1-P.arcCount x (Spacing.regularDistance h j):ℕ):ℝ)) =
    ∫ x in Set.Ico (0:ℝ) 1, ((j.val+1-labelledArcCount a x (Spacing.regularDistance h j):ℕ):ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    have vp : Spacing.regularDistance h j ≤ 1 := by
      dsimp [Spacing.regularDistance]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show j.val+1≤h by omega)
    dsimp only; rw [eq hx vp]
  change (∑ i, ∫ p in Set.Ico (0:ℝ) 1, |(P.arcCount (b i) p:ℝ)-_|)
    = 2*∑ j : Fin (h-1), ∫ x in Set.Ico (0:ℝ) 1, ((j.val+1-P.arcCount x _:ℕ):ℝ) at base
  simp_rw [left,right] at base
  rw [←Equiv.sum_comp σ (fun i => ∫ p in Set.Ico (0:ℝ) 1,
      |(labelledArcCount a (a i) p:ℝ)-(⌊(h:ℝ)*p⌋:ℝ)|)]
  exact base

end Shellsort.JK
