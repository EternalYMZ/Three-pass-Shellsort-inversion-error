import AssembleOperators
import FairCost
import G3ResidualExternal

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

theorem fair_convex (d : ℕ) {f : Test} (hf : convex f) : convex (fair d f) := by
  induction d with
  | zero => exact hf
  | succ d ih => exact step_convex (p:=1/3) (by constructor <;> norm_num) ih

theorem charge_convex (h : ℕ) : convex (charge h) := by
  intro x
  have c := G3.absoluteCost_convex 0 (h/3) x
  simpa only [←fair_charge,fair] using c

theorem canonical_le {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (j : Fin 3) (L : ℕ)
    {f : Test} (hf : convex f) (x : ℕ) :
    full (hit t j) (canonical L) f x ≤ fair 3 f x := by
  rw [full_canonical]
  apply (actual_triple_le ht L j (hf x) (hf (x+1))).trans_eq
  simp only [fair,step,G3.triple,G3.pair]
  ring

theorem stack_fair_le {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (j : Fin 3) (ls : List ℕ)
    {f : Test} (hf : convex f) (x : ℕ) :
    full (hit t j) (stack ls) f x ≤ fair (3*ls.length) f x := by
  induction ls generalizing x with
  | nil => rfl
  | cons L ls ih =>
    change full _ (canonical L ++ stack ls) f x ≤ fair (3*(ls.length+1)) f x
    rw [full_append,show 3*(ls.length+1)=3+(3*ls.length) by omega,fair_add]
    exact (full_mono _ (hit_unit ht j) _ ih x).trans
      (canonical_le ht j L (fair_convex _ hf) x)

theorem fair_two (f : Test) (x : ℕ) :
    fair 2 f x=G3.pair (1/3) (1/3) (f x) (f (x+1)) (f (x+2)) := by
  simp only [fair,step,G3.pair]
  ring

private theorem positive_gain {h : ℕ} (hh : 3≤h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (l : ℕ) :
    let f := fair (h-3) (charge h)
    0<regularGain l t (f 1-f 0) (f 0-2*f 1+f 2) := by
  dsimp only
  let k := h/3
  have hk : 1≤k := by dsimp [k]; omega
  have N : h%3≠0 := by
    intro e
    have d := Nat.dvd_gcd ((Nat.dvd_iff_mod_eq_zero).2 e) (dvd_refl 3)
    rw [hc.gcd_eq_one] at d
    omega
  have cases : h=3*k+1 ∨ h=3*k+2 := by dsimp [k]; omega
  simp only [fair_charge]
  change 0<regularGain l t (G3.absoluteCost (h-3) k 1-G3.absoluteCost (h-3) k 0)
    (G3.absoluteCost (h-3) k 0-2*G3.absoluteCost (h-3) k 1+G3.absoluteCost (h-3) k 2)
  have ku : k≤(h-3)+1 := by dsimp [k]; omega
  have slope := G3.cost_slope (h-3) k 0 (by omega)
  have curve := G3.cost_curvature (h-3) k hk ku
  simp only [Nat.zero_add,Nat.sub_zero] at slope
  rw [slope,show G3.absoluteCost (h-3) k 0-2*G3.absoluteCost (h-3) k 1+
      G3.absoluteCost (h-3) k 2=2*G3.mass (h-3) (k-1) by linarith]
  rcases cases with H|H
  · rw [show h-3=3*k-2 by omega]
    exact (both_marked_classes (l:=l) hk ht).1
  · rw [show h-3=3*k-1 by omega]
    exact (both_marked_classes (l:=l) hk ht).2

theorem markedOperator_mono {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (l : ℕ) (o j : Fin 3)
    {f g : Test} (hle : ∀ x, f x≤g x) (x : ℕ) :
    markedOperator l t o j f x ≤ markedOperator l t o j g x := by
  unfold markedOperator
  apply mul_le_mul_of_nonneg_left
  · let u := residue t (l+1) (color (o.val+1)) j
    let v := residue t (l+1) (color (o.val+2)) j
    have hu : u∈Set.Icc (0:ℝ) 1 := residue_unit ht .. 
    have hv : v∈Set.Icc (0:ℝ) 1 := residue_unit ht ..
    have cmp := step_mono hu (fun y => step_mono hv hle y) x
    change G3.pair u v (f x) (f (x+1)) (f (x+2)) ≤ G3.pair u v (g x) (g (x+1)) (g (x+2))
    simp only [G3.pair,step] at *
    linarith
  · have a := (residue_unit ht l o j).1
    have b := (residue_unit ht l o (color (j.val+2))).1
    positivity

/-- Bound for an entire marked block, keeping the genuine residual rows in
the continuation until the three physical owners have been averaged. -/
theorem complete_marked_strict (n h d l : ℕ) (hc : Nat.Coprime h 3)
    (count : 3+d+(residual n h).length=h) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (canonical (l+1))
      (full (hit t j) (residual n h) (fair d (charge h))) 0) <
    (3*((l:ℝ)+1))*referenceArc h 3 1 := by
  let R := residual n h
  let f := fair (h-3) (charge h)
  have hh : 3≤h := by omega
  have hrs : R.length+d=h-3 := by dsimp [R]; omega
  have ext (x : ℕ) : averageTargets (fun j => full (hit t j) R (fair d (charge h))) x ≤ f x := by
    have e := real_residual_external_le n h (by omega) hc ht (fair d (charge h))
      (fair_convex _ (charge_convex h)) x
    change _ ≤ fair R.length (fair d (charge h)) x at e
    rwa [←fair_add,hrs] at e
  have cmp := Finset.sum_le_sum (s:=Finset.univ)
    (fun (j : Fin 3) _ => markedOperator_mono ht l 0 j ext 0)
  have pos := positive_gain hh hc ht l
  change 0 < regularGain l t (f 1-f 0) (f 0-2*f 1+f 2) at pos
  have deficit := fair_minus_marked l t f 0
  have e : G3.pair (1/3) (1/3) (f 0) (f 1) (f 2)=referenceArc h 3 1 := by
    rw [←fair_two]
    change fair 2 (fair (h-3) (charge h)) 0 = _
    rw [←fair_add,show 2+(h-3)=h-1 by omega,fair_charge_reference]
  change G3.pair (1/3) (1/3) (f 0) (f 1) (f 2) - _ = _ at deficit
  rw [e] at deficit
  rw [block_rotates]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith

theorem complete_marked_le (n h d L : ℕ) (hc : Nat.Coprime h 3)
    (count : 3+d+(residual n h).length=h) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (canonical L)
      (full (hit t j) (residual n h) (fair d (charge h))) 0) ≤
    (3*(L:ℝ))*referenceArc h 3 1 := by
  cases L with
  | zero => simp [zero_block_marks]
  | succ l => simpa only [Nat.cast_succ] using (complete_marked_strict n h d l hc count ht).le

end Shellsort.JK.ThreePhase.Grouping
