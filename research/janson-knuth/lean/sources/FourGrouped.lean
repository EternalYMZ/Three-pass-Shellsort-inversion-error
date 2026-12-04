import FourTailBinomial
import CanonicalBlocks

noncomputable section
open Finset
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

def fourLabels (m : ℕ) : List Row := [(m+1,0),(m+1,1),(m,2),(m,0)]

private def label (m : ℕ) (o : Fin 4) : Row := (ThreePhase.length m o.val,color o.val)

private theorem as_four_labels (m : ℕ) : fourLabels m=List.ofFn (label m) := by
  simp [fourLabels,List.ofFn_succ,label,ThreePhase.length,color]

private theorem erase_four {α : Type*} (v : Fin 4→α) (o : Fin 4) :
    (List.ofFn v).eraseIdx o.val = List.ofFn (fun j : Fin 3 => v (o.succAbove j)) := by
  fin_cases o <;> rfl

private theorem four_weight (m : ℕ) (t : ℝ) (o : Fin 4) (j : Fin 3) :
    weight t j (label m o) = ownerWeight m t o.val j.val := by
  have h0 : color j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have h1 : color ((j.val+2)%3) = color (j.val+2) := by apply Fin.ext; simp [color]
  simp only [weight,owner,label,ownerWeight,ownerProbability,h0,h1]
  ring

private theorem four_hit (m : ℕ) (t : ℝ) (j : Fin 3) (s : Fin 4) :
    hit t j (label m s) = sourceProbability m t s.val j.val := by
  have h0 : color j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [hit,label,sourceProbability,h0]

/-- Original unflattened owner charges for the canonical four-row terminal list,
summed over the three genuine target colours. -/
theorem grouped_actual_four (m : ℕ) (t : ℝ) (f : Test) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (fourLabels m) f 0) = actualFourTest m t f := by
  simp only [as_four_labels,marked_as_erase,erase_four,full_expectation,Nat.zero_add,four_weight,four_hit]
  rw [Finset.sum_comm]
  rfl

/-- Replacing each nonowner atom by its fair value leaves the true owner weights
in the expression. Their total is exactly the number of physical slots in these rows. -/
theorem grouped_fair_four (m : ℕ) (t : ℝ) (f : Test) :
    (∑ j : Fin 3, marked (fun _ => 1/3) (weight t j) (fourLabels m) f 0) =
      (4*(m:ℝ)+2)*fairFourTest f := by
  simp only [as_four_labels,marked_as_erase,erase_four,full_expectation,Nat.zero_add,four_weight]
  rw [Finset.sum_comm,←four_total m t]
  simp only [sum_mul,fairFourTest,testCharge]

private theorem four_list_from_residue {n h : ℕ} (hh : 0<h) (hc : Nat.Coprime h 3)
    (h1 : h%3=1) (r2 : (n%h)%3=2) : residual n h=fourLabels (n/h) := by
  have cases := residual_explicit n h hh hc
  dsimp only at cases
  rw [ite_eq_left h1] at cases
  exact cases.2.2 r2

theorem grouped_four_strict (m k : ℕ) (hk : 1≤k) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (fourLabels m) (G3.absoluteCost (3*k-3) k) 0) <
      (∑ j : Fin 3, marked (fun _ => 1/3) (weight t j) (fourLabels m)
        (G3.absoluteCost (3*k-3) k) 0) := by
  rw [grouped_actual_four,grouped_fair_four]
  exact fair_tail_four_strict m k hk ht

/-- Strict comparison for the actual residual list with all outside complete
triples fair. The list may occur on an arbitrarily long physical input. -/
theorem grouped_physical_four_strict {n k : ℕ} (r2 : (n%(3*k+1))%3=2)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let h := 3*k+1
    let f := G3.absoluteCost (3*k-3) k
    (∑ j : Fin 3, marked (hit t j) (weight t j) (residual n h) f 0) <
      (∑ j : Fin 3, marked (fun _ => 1/3) (weight t j) (residual n h) f 0) := by
  dsimp only
  have hc : Nat.Coprime (3*k+1) 3 := by
    change (3*k+1).gcd 3=1
    rw [Nat.gcd_comm,Nat.gcd_rec,show (3*k+1)%3=1 by omega]
    decide
  rw [four_list_from_residue (by omega) hc (by omega) r2]
  have hk : 1≤k := by
    by_contra! e
    have zero:k=0 := by omega
    simp [zero] at r2
    omega
  exact grouped_four_strict _ k hk ht

end Shellsort.JK.ThreePhase.Grouping
end
