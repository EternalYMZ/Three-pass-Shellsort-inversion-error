import JKSign.Physical
import ReviewJK.ArcCoupling
import Shellsort.F09PhaseCenters

/-! Bounds for the actual owner-conditioned law, using the physical ragged prefix. -/
noncomputable section
namespace Shellsort.JK.FirstError
open Finset Set
open scoped BigOperators

private theorem count_mixed (h g j ell b r : ℕ) (hr : r ≤ h) (hg : 0 < g) (hj : j < g) :
    let Q := ∑ s ∈ range h, arcHits h g j ell (s+h*(if s<r then b+1 else b))
    h*ell/g ≤ Q ∧ Q ≤ h*ell/g+1 := by
  let j' := (j+h*ell)%g
  have hj' : j'<g := Nat.mod_lt _ hg
  have eq := sum_source_arc_endpoint_identity h g j ell hg hj (fun s => if s<r then b+1 else b)
  dsimp only at eq ⊢
  rw [mixed_prefix_count h g j b r hr, mixed_prefix_count h g ((j+h*ell)%g) b r hr,
      residuePrefixCount_formula _ _ _ hg hj, residuePrefixCount_formula _ _ _ hg hj'] at eq
  split_ifs at eq <;> omega

private def hit (h g j ell s b : ℕ) : ℝ := arcHits h g j ell (s+h*b)

private theorem sum_mixed (h g j ell b r : ℕ) (hr : r ≤ h) (hg : 0 < g) (hj : j < g) :
    let Q := ∑ s ∈ range h, hit h g j ell s (if s<r then b+1 else b)
    ((h*ell/g:ℕ):ℝ) ≤ Q ∧ Q ≤ ((h*ell/g:ℕ):ℝ)+1 := by
  have e := count_mixed h g j ell b r hr hg hj
  dsimp only at e ⊢
  exact ⟨by unfold hit; exact_mod_cast e.1,by unfold hit; exact_mod_cast e.2⟩

private def dummy (h g j ell m rem : ℕ) (t : ℝ) (s : ℕ) :=
  mean (bernoulliVectorWeight t (sourceTrialLength m rem s))
    (fun z => hit h g j ell s (bitCount z))

/-- A common extra Bernoulli step extends precisely the first remainder-many sources. -/
private theorem dummy_total (h g j ell m rem : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hr : rem ≤ h) (hg : 0 < g) (hj : j < g) :
    let K : ℝ := (h*ell/g:ℕ)
    K ≤ ∑ s ∈ range h, dummy h g j ell m rem t s ∧
    (∑ s ∈ range h, dummy h g j ell m rem t s) ≤ K+1 := by
  let w := bernoulliVectorWeight t m
  let F := fun s : ℕ => hit h g j ell s
  let A := fun r (z : Fin m → Bool) => ∑ s ∈ range h, F s (if s<r then bitCount z+1 else bitCount z)
  have eq (s : ℕ) : dummy h g j ell m rem t s =
      (1-t) * mean w (fun z => F s (if s<0 then bitCount z+1 else bitCount z)) +
      t * mean w (fun z => F s (if s<rem then bitCount z+1 else bitCount z)) := by
    simp only [Nat.not_lt_zero,ite_false]
    unfold dummy
    by_cases hs : s<rem
    · rw [show sourceTrialLength m rem s = m+1 by simp [sourceTrialLength,hs]]
      simp only [hs,ite_true]
      exact bernoulli_count_succ_mean t m (F s)
    · rw [show sourceTrialLength m rem s = m by simp [sourceTrialLength,hs]]
      simp only [hs,ite_false]
      dsimp [w,F]
      ring
  have ea (r) (hr' : r ≤ h) := prefix_mean_bounds w (A r) (bernoulliVectorWeight_nonneg t ht m)
    (bernoulliVectorWeight_sum t m) ((h*ell/g:ℕ):ℝ) (((h*ell/g:ℕ):ℝ)+1)
    (fun z => sum_mixed h g j ell (bitCount z) r hr' hg hj)
  simp only [eq, sum_add_distrib, ← mul_sum, ← prefix_mean_finset_sum]
  exact prefix_convex_bounds t _ _ _ _ ht.1 ht.2 (ea 0 (Nat.zero_le _)) (ea rem hr)

/-- Uniform mean drift of the true nonowner Bernoulli marginals, at each fixed
original pivot, threshold and owner count, including short or empty sources. -/
theorem physical_hit_drift {n N : ℕ} (g ell : ℕ) (i : Fin n) (y : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) :
    |∑ s : Fin N, (physicalHitProbability g ell i t y s - (ell:ℝ)/g)| ≤ 2 := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let j := (o.val+h*y)%g
  let D := dummy h g j ell (n/h) (n%h) t
  let K : ℝ := (h*ell/g:ℕ)
  have bounds := dummy_total h g j ell (n/h) (n%h) t ht (Nat.mod_lt _ (Nat.succ_pos _)).le hg (Nat.mod_lt _ hg)
  change K ≤ ∑ s ∈ range h,D s ∧ (∑ s ∈ range h,D s) ≤ K+1 at bounds
  have dh (s : Fin N) : physicalHitProbability g ell i t y s = D (o.succAbove s).val := by
    let k := o.succAbove s
    have ne : k.val≠o.val := fun eq => (Fin.succAbove_ne o s) (Fin.ext eq)
    have e (b : ℕ) := phaseArcReward_eq_removed_endpoint h g o.val ell y k.val b hc hl
    change eventMarginal _ _ = mean _ _
    unfold eventMarginal mean
    apply sum_congr rfl
    intro z _
    have z' := e (bitCount z)
    simp only [ne,ite_false] at z'
    change (if pivotArcHit h g o.val ell y k.val (bitCount z) then _ else 0) = _ * hit h g j ell k.val (bitCount z)
    unfold phaseArcReward at z'
    change (if _ then _ else 0) = _ * (arcHits _ _ _ _ _ : ℝ)
    rw [← z']
    split <;> simp [sourceCoordinateWeight,h,o]
  have od : 0 ≤ D o.val ∧ D o.val ≤ 1 :=
    prefix_mean_bounds _ _ (bernoulliVectorWeight_nonneg t ht _) (bernoulliVectorWeight_sum t _) 0 1
      (fun z => ⟨Nat.cast_nonneg _,by unfold hit; exact_mod_cast arcHits_le_one h g j ell (o.val+h*bitCount z) hc hl⟩)
  have split := Fin.sum_univ_succAbove (fun s : Fin h => D s.val) o
  rw [Fin.sum_univ_eq_sum_range D h] at split
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have q0 : 0 ≤ (ell:ℝ)/g := by positivity
  have q1 : (ell:ℝ)/g ≤ 1 := (div_le_one gp).mpr (by exact_mod_cast hl.le)
  have lo : K ≤ (h:ℝ)*((ell:ℝ)/g) := by
    apply (le_div_iff₀ gp).mpr ?_ |> fun e => e.trans_eq (mul_div_assoc ..)
    dsimp [K]
    exact_mod_cast Nat.div_mul_le_self (h*ell) g
  have hi : (h:ℝ)*((ell:ℝ)/g) ≤ K+1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ gp).mpr
    have e := (Nat.lt_mul_div_succ (h*ell) hg).le
    dsimp [K]
    have e' : h*ell ≤ (h*ell/g+1)*g := e.trans_eq (Nat.mul_comm _ _)
    exact_mod_cast e'
  have sc : (h:ℝ)=(N:ℝ)+1 := by simp [h]
  rw [sc,add_mul,one_mul] at lo hi
  simp only [dh, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact abs_le.mpr ⟨by linarith [bounds.1,bounds.2,od.1,od.2],by linarith [bounds.1,bounds.2,od.1,od.2]⟩

end Shellsort.JK.FirstError
end