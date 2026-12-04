import PairedOwners

noncomputable section
namespace Shellsort.JK.Families.Parity

def rawFull : List Pair → Test → Test
  | [], F => F
  | q::l, F => step q.1 (rawFull l F)

def rawDeleted : List Pair → Test → Test
  | [], _ => fun _ => 0
  | q::l, F => fun x => (q.2:ℝ)*rawFull l F x + step q.1 (rawDeleted l F) x

def weight : List Pair → ℕ
  | [] => 0
  | q::l => q.2+weight l

def complement (q : Pair) : Pair := (1-q.1,q.2)

def flatten : List Pair → List Pair
  | [] => []
  | q::l => q::complement q::flatten l

theorem flatten_append (l t : List Pair) : flatten (l++t) = flatten l ++ flatten t := by
  induction l <;> simp_all [flatten]

theorem flatten_len (l : List Pair) : (flatten l).length = 2*l.length := by
  induction l <;> simp_all [flatten]; omega

theorem weight_flatten (l : List Pair) : weight (flatten l) = mass l := by
  induction l <;> simp_all [flatten, weight, complement, mass]; omega

theorem rawFull_perm {l t : List Pair} (hp : l.Perm t) (F : Test) : rawFull l F = rawFull t F := by
  induction hp with
  | nil => rfl
  | cons a e ih => simp only [rawFull, ih]
  | swap a b l => exact commute _ _ _
  | trans ea eb ia ib => exact ia.trans ib

theorem rawDeleted_perm {l t : List Pair} (hp : l.Perm t) (F : Test) : rawDeleted l F = rawDeleted t F := by
  induction hp with
  | nil => rfl
  | cons a e ih => simp only [rawDeleted, ih, rawFull_perm e F]
  | swap a b l =>
    funext x
    simp only [rawDeleted, rawFull, step_add, step_smul]
    rw [commute]
    ring
  | trans ea eb ia ib => exact ia.trans ib

theorem weight_perm {l t : List Pair} (hp : l.Perm t) : weight l = weight t := by
  induction hp with
  | nil => rfl
  | cons a e ih => simp only [weight, ih]
  | swap a b l => simp only [weight]; omega
  | trans ea eb ia ib => exact ia.trans ib

theorem rawFull_flatten (l : List Pair) (F : Test) : rawFull (flatten l) F = full l F := by
  induction l <;> simp_all [flatten,rawFull,full,complement,paired]

theorem rawDeleted_flatten (l : List Pair) (F : Test) : rawDeleted (flatten l) F = removed l F := by
  induction l with
  | nil => rfl
  | cons q l iq =>
    funext x
    simp only [flatten,rawDeleted,rawFull,complement,rawFull_flatten,iq,step_add,step_smul,removed,paired]
    simp only [step, fair]
    ring

theorem raw_paired_bound {l : List Pair} (q : Pair) (pairs : List Pair)
    (perm : l.Perm (q::flatten pairs)) (hp : ∀ z ∈ pairs, z.1 ∈ Set.Icc 0 1)
    {F : Test} (hc : convex2 F) (hm : mirror F) :
    rawDeleted l F 0 ≤ (weight l : ℝ)*benchmark pairs.length F 0 := by
  rw [rawDeleted_perm perm, weight_perm perm]
  simp only [rawDeleted, rawFull_flatten, rawDeleted_flatten, weight, weight_flatten]
  exact weighted_paired_owners pairs q.1 q.2 hp hc hm

/-- Source labels in their original order, starting at a and continuing for len slots. -/
def gather (f : ℕ → Pair) (a : ℕ) (len : ℕ) : List Pair :=
  match len with
  | 0 => []
  | k+1 => f a :: gather f (a+1) k

theorem gather_len (f : ℕ → Pair) (a len : ℕ) : (gather f a len).length = len := by
  induction len generalizing a <;> simp_all [gather]

theorem gather_add (f : ℕ → Pair) (a n m : ℕ) :
    gather f a (n+m) = gather f a n ++ gather f (a+n) m := by
  induction n generalizing a with
  | zero => simp [gather]
  | succ n ih =>
    rw [Nat.succ_add, gather, gather, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 n]

private theorem block_pairs (f : ℕ → Pair) (a k : ℕ)
    (adj : ∀ i, a ≤ i → i+1 < a+2*k → f (i+1) = complement (f i))
    (hp : ∀ i, a ≤ i → i < a+2*k → (f i).1 ∈ Set.Icc 0 1) :
    ∃ ps, gather f a (2*k)=flatten ps ∧ ps.length=k ∧ ∀ q∈ps, q.1 ∈ Set.Icc 0 1 := by
  induction k generalizing a with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨ps,eq,n,ok⟩ := ih (a+2) (fun i hi hi' => adj _ (by omega) (by omega))
      (fun i hi hi' => hp _ (by omega) (by omega))
    refine ⟨f a::ps, ?_, by simp [n], ?_⟩
    · rw [show 2*(k+1)=2*k+1+1 by omega, gather, gather, adj a (by omega) (by omega)]
      change _ :: _ :: gather f (a+2) (2*k) = _
      rw [eq]
      rfl
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hp _ (by omega) (by omega)
      · exact ok _ hq

theorem pack_ragged (f : ℕ → Pair) (r R : ℕ) (hR : R ≤ 2*r+1)
    (adj : ∀ i, i+1 < 2*r+1 → (i+1 < R ↔ i < R) → f (i+1)=complement (f i))
    (hp : ∀ i, i < 2*r+1 → (f i).1 ∈ Set.Icc 0 1) :
    ∃ q ps, (gather f 0 (2*r+1)).Perm (q::flatten ps) ∧ ps.length=r ∧
      ∀ z∈ps, z.1 ∈ Set.Icc 0 1 := by
  let P := R/2
  let Q := r-P
  have hP : P ≤ r := by dsimp [P]; omega
  by_cases hz : R%2=0
  · have e : R=2*P := by dsimp [P]; omega
    obtain ⟨p,A,pn,po⟩ := block_pairs f 0 P
      (fun i hi hi' => adj i (by omega) (by omega)) (fun i _ hi => hp i (by omega))
    obtain ⟨q,B,qn,qo⟩ := block_pairs f (R+1) Q
      (fun i hi hi' => adj i (by dsimp [Q] at *; omega) (by omega))
      (fun i _ hi => hp i (by dsimp [Q] at *; omega))
    refine ⟨f R, p++q, ?_, by simp [pn,qn,Q]; omega, ?_⟩
    · have htotal : 2*r+1=2*P+(2*Q+1) := by dsimp [Q]; omega
      rw [htotal, gather_add, Nat.zero_add, ←e, gather, B, flatten_append, e, A]
      exact List.perm_middle
    · intro z hz
      rcases List.mem_append.mp hz with hl | hr
      · exact po _ hl
      · exact qo _ hr
  · have e : R=2*P+1 := by dsimp [P]; omega
    obtain ⟨p,A,pn,po⟩ := block_pairs f 1 P
      (fun i _ hi => adj i (by omega) (by omega)) (fun i _ hi => hp i (by omega))
    obtain ⟨q,B,qn,qo⟩ := block_pairs f R Q
      (fun i hi hi' => adj i (by dsimp [Q] at *; omega) (by omega))
      (fun i _ hi => hp i (by dsimp [Q] at *; omega))
    refine ⟨f 0, p++q, ?_, by simp [pn,qn,Q]; omega, ?_⟩
    · rw [gather, show 2*r=2*P+2*Q by dsimp [Q]; omega, gather_add,
        show 0+1+2*P=R by omega, A, B, flatten_append]
    · intro z hz
      rcases List.mem_append.mp hz with hl | hr
      · exact po _ hl
      · exact qo _ hr

end Shellsort.JK.Families.Parity

