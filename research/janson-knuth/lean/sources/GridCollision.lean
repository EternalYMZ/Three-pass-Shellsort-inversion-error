import CyclicDifferenceMass

noncomputable section
namespace Shellsort.JK
open Finset
open scoped BigOperators

/-- The seven-slot band around the nonzero regular-grid separation u*g/h. -/
def nearSeparation (h g u : ℕ) : Finset ℕ :=
  (range g).filter (fun j => u*g≤h*j+3*h ∧ h*j≤u*g+3*h)

theorem nearSeparation_card {h g u : ℕ} (hh : 0<h) : (nearSeparation h g u).card ≤ 7 := by
  let S := nearSeparation h g u
  by_cases pos : S.Nonempty
  · let a := S.min' pos
    have minmem := S.min'_mem pos
    have b := (mem_filter.mp minmem).2
    have sub : S ⊆ Icc a (a+6) := by
      intro i hi
      have p := (mem_filter.mp hi).2
      apply mem_Icc.mpr
      refine ⟨S.min'_le i hi,?_⟩
      apply (Nat.mul_le_mul_left_iff hh).mp
      change h*i ≤ h*(S.min' pos+6)
      rw [Nat.mul_add]
      omega
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    change S.card≤7
    omega
  · rw [show nearSeparation h g u=∅ by exact not_nonempty_iff_eq_empty.mp pos]
    decide

theorem nearSeparation_distance {h g u j r : ℕ} (hh : 0<h) (hu : 0<u) (last : u<h)
    (region : h*r+3*h≤g) (mem : j∈nearSeparation h g u) : r≤j ∧ j+r≤g := by
  have q := (mem_filter.mp mem).2
  have low : g≤u*g := by simpa using Nat.mul_le_mul_right g (show 1≤u by omega)
  have high : (u+1)*g≤h*g := Nat.mul_le_mul_right _ last
  constructor
  · apply (Nat.mul_le_mul_left_iff hh).mp
    omega
  · apply (Nat.mul_le_mul_left_iff hh).mp
    rw [Nat.mul_add]
    rw [Nat.add_mul,one_mul] at high
    omega

/-- Near-collision probability of two actual binomial base displacements.
The time parameter may be arbitrarily large relative to the circle. -/
theorem binomial_separation_probability {h g u : ℕ} (hh : 0<h) (hu : 0<u) (last : u<h)
    (large : 6*h≤g) (m : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    (∑ j ∈ nearSeparation h g u, cyclicDifferenceMass g m t j) ≤ 14*(h:ℝ)/g := by
  let r := g/(2*h)
  have den : 0<2*h := by omega
  have base : r*(2*h)≤g := Nat.div_mul_le_self _ _
  have room : h*r+3*h≤g := by
    have e : r*(2*h)=2*(h*r) := by ring
    omega
  have rbig : (g:ℝ) ≤ 2*h*((r:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ g den).le
  have gp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have factor : 1/((r:ℝ)+1)≤2*(h:ℝ)/g := by
    rw [div_le_div_iff₀ (by positivity) gp,one_mul]
    exact rbig
  have each (j : ℕ) (mem : j∈nearSeparation h g u) : cyclicDifferenceMass g m t j ≤ 2*(h:ℝ)/g := by
    have d := nearSeparation_distance hh hu last room mem
    exact (cyclicDifferenceMass_far (by omega) m t ht d.1 d.2).trans factor
  have bound := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at bound
  have cap : ((nearSeparation h g u).card:ℝ)≤7 := by exact_mod_cast nearSeparation_card (g:=g) (u:=u) hh
  have paid := mul_le_mul_of_nonneg_right cap (by positivity : 0≤2*(h:ℝ)/g)
  exact bound.trans (paid.trans_eq (by ring))

/-- The union-of-residues expression is a probability under the two sampled
binomial counts, including zero time and degenerate thresholds. -/
theorem binomial_near_collision {h g u : ℕ} (hh : 0<h) (hu : 0<u) (last : u<h)
    (large : 6*h≤g) (m : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    binomialDifferenceMean m t (fun z =>
      if (⌊z⌋:ZMod g).val∈nearSeparation h g u then 1 else 0) ≤ 14*(h:ℝ)/g := by
  let _ : NeZero g := ⟨by omega⟩
  let S := nearSeparation h g u
  have atom (z : ℝ) : (∑ j ∈ S, if (⌊z⌋:ZMod g)=(j:ZMod g) then (1:ℝ) else 0) =
      (if (⌊z⌋:ZMod g).val∈S then 1 else 0) := by
    let q : ZMod g := ⌊z⌋
    have rep (i : ℕ) (hi : i∈S) : (q=(i:ZMod g)) ↔ q.val=i := by
      have small := mem_range.mp (mem_filter.mp hi).1
      constructor
      · intro e; simp only [e,ZMod.val_natCast_of_lt small]
      · intro e; rw [←e,ZMod.natCast_zmod_val]
    change (∑ i ∈ S, if q=(i:ZMod g) then (1:ℝ) else 0) = if q.val∈S then 1 else 0
    calc _ = ∑ i ∈ S, if q.val=i then (1:ℝ) else 0 := sum_congr rfl (fun i hi => if_congr (rep i hi) rfl rfl)
         _ = _ := by simp
  have bound := binomial_separation_probability hh hu last large m t ht
  change (∑ j ∈ S, cyclicDifferenceMass g m t j) ≤ _ at bound
  unfold cyclicDifferenceMass binomialDifferenceMean at bound
  rw [←prefix_mean_finset_sum] at bound
  simp_rw [←prefix_mean_finset_sum,Int.cast_natCast,atom] at bound
  exact bound

end Shellsort.JK
