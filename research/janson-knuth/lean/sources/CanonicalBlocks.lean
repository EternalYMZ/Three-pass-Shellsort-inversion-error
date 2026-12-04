import GroupedOutcome
import G3Regular

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

def canonical (L : ℕ) : List Row := [(L,0),(L,1),(L,2)]

def repeated (A : List Row) (d : ℕ) : List Row := (List.replicate d A).flatten

private theorem normalized_colours (h a b : ℕ) :
    color (h*(a+b)) = color ((h%3)*(a%3+b)) := by
  apply Fin.ext
  simp only [color,Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

theorem block_perm (L a h : ℕ) (hc : Nat.Coprime h 3) :
    (block h L a).Perm (canonical L) := by
  have nn : h%3≠0 := by
    intro e
    have d := Nat.dvd_gcd ((Nat.dvd_iff_mod_eq_zero).2 e) (dvd_refl 3)
    rw [hc.gcd_eq_one] at d
    omega
  have hcases : h%3=1 ∨ h%3=2 := by omega
  have acases : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  unfold block canonical
  have h0 := normalized_colours h a 0
  rw [Nat.add_zero,Nat.add_zero] at h0
  rw [h0,normalized_colours h a 1,normalized_colours h a 2]
  apply List.Perm.map (fun c : Fin 3 => (L,c)) (l₁:=[_,_,_]) (l₂:=[0,1,2])
  rcases hcases with H|H <;> rcases acases with A|A|A <;> rw [H,A] <;> decide

theorem repeated_congr {A B : List Row} (e : A.Perm B) (d : ℕ) :
    (repeated A d).Perm (repeated B d) := by
  induction d with
  | zero => exact List.Perm.refl _
  | succ d ih => simpa only [repeated,List.replicate_succ,List.flatten_cons] using e.append ih

/-- Standard phase order is shared by every full physical block,
regardless of its first source and orientation. -/
theorem canonical_partition (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3) :
    (physicalRows n h).Perm
      ((repeated (canonical (n/h+1)) ((n%h)/3) ++
        repeated (canonical (n/h)) ((h-n%h)/3)) ++ residual n h) := by
  apply (physical_partition n h hh).trans
  rw [List.flatten_append]
  exact ((repeated_congr (block_perm _ _ _ hc) _).append
    (repeated_congr (block_perm _ _ _ hc) _)).append_right _


/-- The exact terminal lists in all six allowed physical cases. In the
two-source family the order is always colour zero followed by colour two. -/
theorem residual_explicit (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3) :
    let m := n/h
    let r := n%h
    if h%3=1 then
      (r%3=0 → residual n h=[(m,0)]) ∧
      (r%3=1 → residual n h=[(m+1,0)]) ∧
      (r%3=2 → residual n h=[(m+1,0),(m+1,1),(m,2),(m,0)])
    else
      (r%3=0 → residual n h=[(m,0),(m,2)]) ∧
      (r%3=1 → residual n h=[(m+1,0),(m,2)]) ∧
      (r%3=2 → residual n h=[(m+1,0),(m+1,2)]) := by
  dsimp only
  rcases residual_cases n h hh hc with ⟨H,P⟩|⟨H,P⟩
  all_goals
    simp only [H,↓reduceIte,show ¬(2:ℕ)=1 by decide]
    rcases P with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    all_goals
      simp [a,b,residual,segment,gather,color,Nat.mul_mod,Nat.add_mod,H]

theorem marked_linear {α : Type*} (p w v : α → ℝ) (a b : ℝ) (L : List α) (f : Test) (x : ℕ) :
    marked p (fun s => a*w s+b*v s) L f x =
      a*marked p w L f x + b*marked p v L f x := by
  induction L generalizing x with
  | nil => simp [marked]
  | cons u us ih => simp only [marked,step,ih]; ring

def weight (t : ℝ) (j : Fin 3) (s : Row) :=
  (owner t j s + owner t (color (j.val+2)) s)/2

/-- One target-specific marked operator already includes both physical arc
shifts, with their actual weights. -/
theorem conditional_targets (n m : ℕ) (t : ℝ) :
    conditionalScore n m t = ∑ j : Fin 3,
      marked (hit t j) (weight t j) (physicalRows n (m+1)) (charge (m+1)) 0 := by
  rw [conditional_as_outcomes]
  have W (j : Fin 3) : weight t j =
      fun s => (1/2:ℝ)*owner t j s + (1/2:ℝ)*owner t (color (j.val+2)) s := by
    funext s
    unfold weight
    ring
  simp only [W,marked_linear,Fin.sum_univ_three,outcome]
  norm_num [color]
  ring

end Shellsort.JK.ThreePhase.Grouping
