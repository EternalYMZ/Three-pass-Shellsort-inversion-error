import TernaryOwners

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

abbrev Row := ℕ × Fin 3

/-- Consecutive real sources in their original left-to-right order. -/
def gather (f : ℕ → Row) (a : ℕ) : ℕ → List Row
  | 0 => []
  | m+1 => f a :: gather f (a+1) m

theorem gather_ofFn (f : ℕ → Row) (a m : ℕ) :
    gather f a m = List.ofFn (fun i : Fin m => f (a+i.val)) := by
  induction m generalizing a with
  | zero => simp [gather]
  | succ m ih =>
    rw [gather,List.ofFn_succ,ih]
    simp only [Fin.val_zero,add_zero,Fin.val_succ]
    congr 2
    funext i
    congr 1
    omega

theorem gather_append (f : ℕ → Row) (a u v : ℕ) :
    gather f a (u+v) = gather f a u ++ gather f (a+u) v := by
  induction u generalizing a with
  | zero => simp [gather]
  | succ u ih =>
    rw [show u+1+v=(u+v)+1 by omega,gather,gather,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

private theorem gather_congr {f g : ℕ → Row} (a m : ℕ)
    (e : ∀ s, a≤s → s<a+m → f s=g s) : gather f a m=gather g a m := by
  rw [gather_ofFn,gather_ofFn]
  congr 1
  funext i
  apply e <;> omega

def segment (h L a m : ℕ) := gather (fun s => (L,color (h*s))) a m

def block (h L a : ℕ) : List Row :=
  [(L,color (h*a)),(L,color (h*(a+1))),(L,color (h*(a+2)))]

theorem segment_period (h L a u m : ℕ) :
    segment h L (a+3*u) m = segment h L a m := by
  simp only [segment,gather_ofFn]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  change (h*(a+3*u+i.val))%3 = (h*(a+i.val))%3
  rw [show h*(a+3*u+i.val)=h*(a+i.val)+3*(h*u) by ring]
  simp

private theorem segment_append (h L a u v : ℕ) :
    segment h L a (u+v) = segment h L a u ++ segment h L (a+u) v :=
  gather_append _ _ _ _

theorem segment_blocks (h L a d r : ℕ) :
    segment h L a (3*d+r) =
      (List.replicate d (block h L a)).flatten ++ segment h L a r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 3*(d+1)+r=3+(3*d+r) by omega,segment_append]
    rw [show a+3=a+3*1 by omega,segment_period,ih,List.replicate_succ]
    simp [segment,block,gather]

def physicalRows (n h : ℕ) : List Row := List.ofFn (fun i : Fin h =>
  (physicalLength n h i.val, color (h*i.val)))

def longBlocks (n h : ℕ) : List (List Row) :=
  List.replicate (n%h/3) (block h (n/h+1) 0)

def shortBlocks (n h : ℕ) : List (List Row) :=
  List.replicate ((h-n%h)/3) (block h (n/h) (n%h))

def residual (n h : ℕ) : List Row :=
  segment h (n/h+1) 0 ((n%h)%3) ++ segment h (n/h) (n%h) ((h-n%h)%3)

/-- Genuine source lengths and phases split into equal-length triples and
the two short terminal pieces. The permutation retains repeated rows. -/
theorem physical_partition (n h : ℕ) (hh : 0<h) :
    (physicalRows n h).Perm
      ((longBlocks n h ++ shortBlocks n h).flatten ++ residual n h) := by
  let r := n%h
  let f := fun s => (physicalLength n h s,color (h*s))
  have hR : r≤h := (Nat.mod_lt n hh).le
  have allRows : physicalRows n h=gather f 0 h := by simp [physicalRows,gather_ofFn,f]
  have long : gather f 0 r = segment h (n/h+1) 0 r := by
    apply gather_congr
    intro s _ hs
    simp [f,physicalLength,sourceTrialLength,show s<n%h from by simpa [r] using hs]
  have short : gather f r (h-r)=segment h (n/h) r (h-r) := by
    apply gather_congr
    intro s hs _
    simp [f,physicalLength,sourceTrialLength,show ¬s<n%h from not_lt.mpr hs]
  have splitL : segment h (n/h+1) 0 r =
      (longBlocks n h).flatten ++ segment h (n/h+1) 0 (r%3) := by
    simpa only [longBlocks,Nat.div_add_mod,r] using segment_blocks h (n/h+1) 0 (r/3) (r%3)
  have splitS : segment h (n/h) r (h-r) =
      (shortBlocks n h).flatten ++ segment h (n/h) r ((h-r)%3) := by
    simpa only [shortBlocks,Nat.div_add_mod,r] using segment_blocks h (n/h) r ((h-r)/3) ((h-r)%3)
  have first : gather f 0 h = gather f 0 r ++ gather f r (h-r) := by
    simpa only [Nat.add_sub_of_le hR,zero_add] using gather_append f 0 r (h-r)
  rw [allRows,first,long,short,splitL,splitS,List.flatten_append]
  let A := (longBlocks n h).flatten
  let B := segment h (n/h+1) 0 (r%3)
  let C := (shortBlocks n h).flatten
  let D := segment h (n/h) r ((h-r)%3)
  change ((A++B)++(C++D)).Perm ((A++C)++(B++D))
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=B) (l₂:=C)).append_right D).append_left A

theorem residual_length (n h : ℕ) :
    (residual n h).length=(n%h)%3+(h-n%h)%3 := by
  simp [residual,segment,gather_ofFn]

/-- The physical source division gives exactly one, two or four remaining
sources. The long/short counts are recorded separately. -/
theorem residual_cases (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3) :
    let a := (n%h)%3
    let b := (h-n%h)%3
    (h%3=1 ∧ ((a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=2))) ∨
    (h%3=2 ∧ ((a=0 ∧ b=2) ∨ (a=1 ∧ b=1) ∨ (a=2 ∧ b=0))) := by
  dsimp only
  have hn : ¬3∣h := by
    intro hd
    have d := Nat.dvd_gcd hd (dvd_refl 3)
    rw [hc.gcd_eq_one] at d
    omega
  have ne : h%3≠0 := fun e => hn ((Nat.dvd_iff_mod_eq_zero).2 e)
  have lt := Nat.mod_lt n hh
  omega

end Shellsort.JK.ThreePhase.Grouping
