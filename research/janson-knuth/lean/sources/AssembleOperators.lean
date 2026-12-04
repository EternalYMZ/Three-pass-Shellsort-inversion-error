import CanonicalBlocks
import G3Rotation

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

def convex (f : Test) := ∀ x, 0≤f x-2*f (x+1)+f (x+2)

theorem step_mono {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) {f g : Test} (h : ∀ x, f x≤g x) (x : ℕ) :
    step p f x ≤ step p g x :=
  add_le_add (mul_le_mul_of_nonneg_left (h x) (by linarith [hp.2]))
    (mul_le_mul_of_nonneg_left (h (x+1)) hp.1)

theorem step_convex {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) {f : Test} (hf : convex f) :
    convex (step p f) := by
  intro x
  have a := mul_nonneg (show 0≤1-p by linarith [hp.2]) (hf x)
  have b := mul_nonneg hp.1 (hf (x+1))
  simp only [step]
  linarith

theorem full_mono {α : Type*} (p : α → ℝ) (hp : ∀ a, p a∈Set.Icc (0:ℝ) 1)
    (L : List α) {f g : Test} (h : ∀ x, f x≤g x) (x : ℕ) :
    full p L f x ≤ full p L g x := by
  induction L generalizing x with
  | nil => exact h x
  | cons a as ih => exact step_mono (hp a) ih x

theorem full_convex {α : Type*} (p : α → ℝ) (hp : ∀ a, p a∈Set.Icc (0:ℝ) 1)
    (L : List α) {f : Test} (hf : convex f) : convex (full p L f) := by
  induction L with
  | nil => exact hf
  | cons a as ih => exact step_convex (hp a) ih

theorem marked_mono {α : Type*} (p w : α → ℝ) (hp : ∀ a, p a∈Set.Icc (0:ℝ) 1)
    (hw : ∀ a, 0≤w a) (L : List α) {f g : Test} (h : ∀ x, f x≤g x) (x : ℕ) :
    marked p w L f x ≤ marked p w L g x := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons a as ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (full_mono p hp as h x) (hw a))
      (step_mono (hp a) ih x)

theorem full_step {α : Type*} (p : α → ℝ) (as : List α) (v : ℝ) (f : Test) :
    full p as (step v f) = step v (full p as f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [full,ih,step_comm (p a) v]

theorem step_marked {α : Type*} (p w : α → ℝ) (as : List α) (v : ℝ) (f : Test) :
    marked p w as (step v f) = step v (marked p w as f) := by
  induction as with
  | nil => funext x; simp [marked,step]
  | cons a as ih =>
    funext x
    simp only [marked,full_step,ih,step]
    ring

theorem commute {α : Type*} (p w : α → ℝ) (as bs : List α) (f : Test) :
    marked p w as (full p bs f) = full p bs (marked p w as f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [full,step_marked,ih]

theorem full_commute {α : Type*} (p : α → ℝ) (as bs : List α) (f : Test) :
    full p as (full p bs f) = full p bs (full p as f) := by
  rw [← full_append,← full_append]
  exact full_perm p (List.perm_append_comm ..) f

theorem marked_split {α : Type*} (p w : α → ℝ) (as bs : List α) (f : Test) (x : ℕ) :
    marked p w (as++bs) f x =
      marked p w as (full p bs f) x + marked p w bs (full p as f) x := by
  rw [marked_append,commute p w bs as]

def stack (ls : List ℕ) := (ls.map canonical).flatten

def lengths (n h : ℕ) := List.replicate ((n%h)/3) (n/h+1) ++ List.replicate ((h-n%h)/3) (n/h)

theorem stack_lengths (n h : ℕ) : stack (lengths n h) =
    repeated (canonical (n/h+1)) ((n%h)/3) ++ repeated (canonical (n/h)) ((h-n%h)/3) := by
  simp [stack,lengths,repeated]

theorem stack_length (ls : List ℕ) : (stack ls).length=3*ls.length := by
  induction ls with
  | nil => simp [stack]
  | cons L ls ih =>
    change (canonical L++stack ls).length=3*(L::ls).length
    simp [ih,canonical]
    omega

def sourceWeight (ls : List Row) := (ls.map Prod.fst).sum

theorem weight_physical (n m : ℕ) : sourceWeight (physicalRows n (m+1)) = n := by
  have e := Fintype.card_congr (positionChainEquiv n (m+1) (Nat.succ_pos m))
  unfold ChainCoordinate at e
  simp only [Fintype.card_sigma,Fintype.card_fin] at e
  simpa [sourceWeight,physicalRows,List.sum_ofFn,physicalLength,Fin.sum_univ_succ] using e.symm

theorem weight_nonneg {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (j : Fin 3) (s : Row) :
    0≤weight t j s := by
  have a := (residue_unit ht (s.1-1) s.2 j).1
  have b := (residue_unit ht (s.1-1) s.2 (color (j.val+2))).1
  unfold weight owner
  positivity

theorem hit_unit {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (j : Fin 3) (s : Row) :
    hit t j s∈Set.Icc (0:ℝ) 1 := residue_unit ht s.1 s.2 j

theorem full_canonical (t : ℝ) (j : Fin 3) (L : ℕ) (f : Test) (x : ℕ) :
    full (hit t j) (canonical L) f x =
      G3.triple (residue t L 0 j) (residue t L 1 j) (residue t L 2 j)
        (f x) (f (x+1)) (f (x+2)) (f (x+3)) := by
  simp only [full,canonical,hit,step,G3.triple,G3.pair]
  ring

/-- Full canonical triples are exactly target-independent count operators. -/
theorem stack_independent (t : ℝ) (j : Fin 3) (ls : List ℕ) (f : Test) :
    full (hit t j) (stack ls) f = full (hit t 0) (stack ls) f := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    change full _ (canonical L++stack ls) _ = full _ (canonical L++stack ls) _
    rw [full_append,full_append,ih]
    funext x
    rw [full_canonical,full_canonical,unmarked_target_independent]

theorem block_marks (t : ℝ) (j : Fin 3) (l : ℕ) (f : Test) (x : ℕ) :
    marked (hit t j) (weight t j) (canonical (l+1)) f x =
      ((l:ℝ)+1)*∑ o : Fin 3, markedOperator l t o j f x := by
  simp only [Fin.sum_univ_three,marked,full,canonical,step,hit,owner,weight,markedOperator,G3.pair]
  norm_num [color]
  ring

/-- Averaging the three owners in one true positive-length block extracts
the uniformly rotated continuation, even when the latter depends on the target. -/
theorem block_rotates (t : ℝ) (l : ℕ) (F : Fin 3 → Test) (x : ℕ) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (canonical (l+1)) (F j) x) =
      (3*((l:ℝ)+1)) * ∑ j : Fin 3, markedOperator l t 0 j (averageTargets F) x := by
  simp only [block_marks]
  rw [← Finset.mul_sum,Finset.sum_comm,average_three_marked]
  ring

theorem zero_block_marks (t : ℝ) (j : Fin 3) (f : Test) (x : ℕ) :
    marked (hit t j) (weight t j) (canonical 0) f x = 0 := by simp [marked,full,canonical,step,weight,owner]

end Shellsort.JK.ThreePhase.Grouping
