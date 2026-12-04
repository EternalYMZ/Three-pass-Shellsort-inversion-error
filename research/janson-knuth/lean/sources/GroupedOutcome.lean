import SourcePartition

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

abbrev Test := ℕ → ℝ

def step (p : ℝ) (f : Test) (x : ℕ) := (1-p)*f x + p*f (x+1)

def full {α : Type*} (p : α → ℝ) : List α → Test → Test
  | [], f => f
  | a::as, f => step (p a) (full p as f)

/-- Sum over one distinguished row, leaving all other Bernoulli trials intact. -/
def marked {α : Type*} (p w : α → ℝ) : List α → Test → Test
  | [], _ => fun _ => 0
  | a::as, f => fun x => w a * full p as f x + step (p a) (marked p w as f) x

theorem step_comm (p q : ℝ) (f : Test) : step p (step q f) = step q (step p f) := by
  funext x
  simp only [step]
  ring

theorem full_perm {α : Type*} (p : α → ℝ) {l l' : List α} (eq : l.Perm l')
    (f : Test) : full p l f = full p l' f := by
  induction eq with
  | nil => rfl
  | cons a _ ih => simp only [full,ih]
  | swap a b c => exact step_comm .. 
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem marked_perm {α : Type*} (p w : α → ℝ) {l l' : List α} (eq : l.Perm l')
    (f : Test) : marked p w l f = marked p w l' f := by
  induction eq with
  | nil => rfl
  | cons a h ih => simp only [marked,ih,full_perm p h]
  | swap a b c =>
    funext x
    simp only [marked,full,step]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem full_append {α : Type*} (p : α → ℝ) (a b : List α) (f : Test) :
    full p (a++b) f = full p a (full p b f) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,full,ih]

theorem marked_append {α : Type*} (p w : α → ℝ) (a b : List α) (f : Test) (x : ℕ) :
    marked p w (a++b) f x =
      marked p w a (full p b f) x + full p a (marked p w b f) x := by
  induction a generalizing x with
  | nil => simp [marked,full]
  | cons u us ih =>
    simp only [List.cons_append,marked,full,full_append,step,ih]
    ring

private theorem full_add {α : Type*} (p : α → ℝ) (a : List α) (f g : Test) (x : ℕ) :
    full p a (fun z => f z + g z) x = full p a f x + full p a g x := by
  induction a generalizing x with
  | nil => rfl
  | cons u as ih => simp only [full,step,ih]; ring

/-- Contributions with the marked source inside one of the given triples,
the suffix payoff being applied after every unmarked source. -/
def markedBlocks (p w : Row → ℝ) : List (List Row) → Test → Test
  | [], _ => fun _ => 0
  | A::as, f => fun x => marked p w A (full p as.flatten f) x +
      full p A (markedBlocks p w as f) x

theorem marked_blocks_eq (p w : Row → ℝ) (bs : List (List Row)) (f : Test) :
    marked p w bs.flatten f = markedBlocks p w bs f := by
  induction bs with
  | nil => rfl
  | cons a as ih =>
    funext x
    simp only [List.flatten_cons,marked_append,markedBlocks,ih]

private def bitMean {m : ℕ} (p : Fin m → ℝ) (f : Test) (x : ℕ) :=
  mean (productWeight (fun i => bernoulliWeight (p i))) (fun z => f (x+bitCount z))

private theorem bitMean_succ {m : ℕ} (p : Fin (m+1) → ℝ) (f : Test) (x : ℕ) :
    bitMean p f x = step (p 0) (bitMean (fun i => p i.succ) f) x := by
  let d := fun b : Bool => if b then 1 else (0:ℕ)
  have W (b : Bool) (z : Fin m → Bool) :
      productWeight (fun i => bernoulliWeight (p i)) (Fin.cons b z) =
      bernoulliWeight (p 0) b * productWeight (fun i => bernoulliWeight (p i.succ)) z := by
    simp [productWeight,Fin.prod_univ_succ]
  have C (b : Bool) (z : Fin m → Bool) : bitCount (Fin.cons b z) = d b + bitCount z := by
    exact bitCount_cons b z
  unfold bitMean mean step
  rw [←(Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,W,C,Fintype.sum_bool,d,
    bernoulliWeight,Bool.false_eq_true,ite_false,ite_true,← Nat.add_assoc,Nat.add_zero,mul_assoc,
    ← Finset.mul_sum]
  rw [add_comm]

theorem full_expectation {α : Type*} {m : ℕ} (p : α → ℝ) (s : Fin m → α) (f : Test) (x : ℕ) :
    full p (List.ofFn s) f x =
      mean (productWeight (fun i => bernoulliWeight (p (s i)))) (fun z => f (x+bitCount z)) := by
  change _ = bitMean _ _ _
  induction m generalizing x with
  | zero => simp [full,bitMean,mean,productWeight,bitCount]
  | succ m ih =>
    rw [List.ofFn_succ,full,bitMean_succ]
    simp only [step,ih]

theorem marked_as_erase {α : Type*} {m : ℕ} (p w : α → ℝ) (s : Fin m → α) (f : Test) (x : ℕ) :
    marked p w (List.ofFn s) f x =
      ∑ i : Fin m, w (s i)*full p ((List.ofFn s).eraseIdx i.val) f x := by
  induction m generalizing x with
  | zero => simp [marked]
  | succ m ih =>
    rw [List.ofFn_succ,marked,Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.eraseIdx_cons_zero,Fin.val_succ,List.eraseIdx_cons_succ,full]
    congr 1
    simp only [step,ih,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem erase_ofFn {α : Type*} {m : ℕ} (s : Fin (m+1) → α) (o : Fin (m+1)) :
    (List.ofFn s).eraseIdx o.val = List.ofFn (fun j : Fin m => s (o.succAbove j)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx,o.isLt]
  · intro j hleft hright
    have hm : j < m := by simpa using hright
    let k : Fin m := ⟨j,hm⟩
    by_cases hj : j < o.val
    · rw [List.getElem_eraseIdx_of_lt hleft hj,List.getElem_ofFn,List.getElem_ofFn]
      exact congrArg s (Fin.succAbove_of_castSucc_lt o k hj).symm
    · rw [List.getElem_eraseIdx_of_ge hleft (by omega),List.getElem_ofFn,List.getElem_ofFn]
      exact congrArg s (Fin.succAbove_of_le_castSucc o k (le_of_not_gt hj)).symm

def hit (t : ℝ) (j : Fin 3) (s : Row) : ℝ := residue t s.1 s.2 j

/-- The factor L is the actual number of eligible pivot slots; the owner's
trial count has its marked slot removed. -/
def owner (t : ℝ) (j : Fin 3) (s : Row) : ℝ := s.1 * residue t (s.1-1) s.2 j

def charge (h : ℕ) (x : ℕ) : ℝ := |(x:ℝ)-((h/3:ℕ):ℝ)|

def outcome (n h : ℕ) (t : ℝ) (shift : ℕ) (j : Fin 3) : ℝ :=
  marked (hit t (color (j.val+shift))) (owner t j) (physicalRows n h) (charge h) 0

theorem outcome_by_owner (n m : ℕ) (t : ℝ) (shift : ℕ) (j : Fin 3) :
    outcome n (m+1) t shift j = ∑ o : Fin (m+1),
      (physicalLength n (m+1) o.val:ℝ) * residue t (physicalLength n (m+1) o.val-1)
        (color ((m+1)*o.val)) j * targetScore n m t o (color (j.val+shift)) := by
  unfold outcome physicalRows
  rw [marked_as_erase]
  apply Finset.sum_congr rfl
  intro o _
  rw [erase_ofFn,full_expectation]
  simp [owner,targetScore,absoluteCost,charge,hit]

theorem conditional_as_outcomes (n m : ℕ) (t : ℝ) :
    conditionalScore n m t =
      ((∑ j : Fin 3, outcome n (m+1) t 0 j) + ∑ j : Fin 3, outcome n (m+1) t 1 j)/2 := by
  classical
  simp only [outcome_by_owner]
  rw [Finset.sum_comm (f:=fun _ (_ : Fin (m+1)) => _),
      Finset.sum_comm (s:=Finset.univ (α:=Fin 3)) (t:=Finset.univ (α:=Fin (m+1)))]
  unfold conditionalScore markedShift
  simp only [mul_div_assoc',mul_add,Finset.mul_sum,← mul_assoc,← Finset.sum_div,Finset.sum_add_distrib]

/-- A fixed target has exactly two contributions: the marked slot lies in
a complete block, or it lies in the canonical terminal rows. -/
def splitOutcome (n h : ℕ) (t : ℝ) (shift : ℕ) (j : Fin 3) : ℝ :=
  let p := hit t (color (j.val+shift))
  let w := owner t j
  let B := longBlocks n h ++ shortBlocks n h
  let R := residual n h
  markedBlocks p w B (full p R (charge h)) 0 + full p B.flatten (marked p w R (charge h)) 0

theorem outcome_partition (n h : ℕ) (hh : 0<h) (t : ℝ) (shift : ℕ) (j : Fin 3) :
    outcome n h t shift j = splitOutcome n h t shift j := by
  unfold outcome splitOutcome
  rw [marked_perm _ _ (physical_partition n h hh),marked_append,marked_blocks_eq]

/-- Exact physical regrouping at all n and h, before any probability inequality. -/
theorem conditional_partition (n m : ℕ) (t : ℝ) :
    conditionalScore n m t =
      ((∑ j : Fin 3, splitOutcome n (m+1) t 0 j) + ∑ j : Fin 3, splitOutcome n (m+1) t 1 j)/2 := by
  rw [conditional_as_outcomes]
  simp only [outcome_partition n (m+1) (Nat.succ_pos m)]

end Shellsort.JK.ThreePhase.Grouping
