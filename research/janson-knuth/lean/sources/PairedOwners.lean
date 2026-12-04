import Mathlib.Tactic

/-! The comparison for physical pairs of equal-length sources. Each individual
bit contributes minus or plus one, so a pair's possible displacements are
minus two, zero and two. All functions below are evaluated on the real line. -/
noncomputable section
namespace Shellsort.JK.Families.Parity

abbrev Test := ℝ → ℝ
def step (p : ℝ) (F : Test) (x : ℝ) := (1-p)*F (x-1)+p*F (x+1)
abbrev fair := step (1/2)
def paired (p : ℝ) (F : Test) := step p (step (1-p) F)
def mirror (F : Test) := ∀ x, F (-x) = F x
def convex2 (F : Test) := ∀ x, 2*F x ≤ F (x-2)+F (x+2)

theorem abs_mirror : mirror (fun x => |x|) := abs_neg

theorem abs_convex : convex2 (fun x => |x|) := by
  intro x
  have e := abs_add_le (x-2) (x+2)
  rw [show x-2+(x+2)=2*x by ring, abs_mul] at e
  simpa using e

theorem commute (p q : ℝ) (F : Test) : step p (step q F) = step q (step p F) := by
  funext x
  simp only [step]
  ring_nf

theorem step_add (p : ℝ) (F G : Test) : step p (fun x => F x+G x) = fun x => step p F x+step p G x := by
  funext x
  simp only [step]
  ring

theorem step_smul (p c : ℝ) (F : Test) : step p (fun x => c*F x) = fun x => c*step p F x := by
  funext x
  simp only [step]
  ring

theorem step_convex {F : Test} (hF : convex2 F) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    convex2 (step p F) := by
  intro x
  have a := mul_le_mul_of_nonneg_left (hF (x-1)) (sub_nonneg.mpr hp.2)
  have b := mul_le_mul_of_nonneg_left (hF (x+1)) hp.1
  simp only [step]
  ring_nf at a b ⊢
  linarith

theorem step_monotone {p : ℝ} (hp : p ∈ Set.Icc 0 1) {F G : Test} (le : ∀ x, F x ≤ G x) (x : ℝ) :
    step p F x ≤ step p G x :=
  add_le_add (mul_le_mul_of_nonneg_left (le _) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (le _) hp.1)

theorem pair_compare {F : Test} (hf : convex2 F) (p x : ℝ) :
    paired p F x ≤ fair (fair F) x := by
  have q := mul_nonneg (sq_nonneg (p-1/2))
    (sub_nonneg.mpr (hf x))
  simp only [paired, fair, step]
  ring_nf at q ⊢
  linarith

theorem fair_mirror {F : Test} (hf : mirror F) : mirror (fair F) := by
  intro x
  simp only [fair, step, show -x-1=-(x+1) by ring, show -x+1=-(x-1) by ring, hf (x+1), hf (x-1)]
  ring

theorem pair_mirror {F : Test} (hf : mirror F) (p : ℝ) : mirror (paired p F) := by
  intro x
  simp only [paired, step]
  have a := hf (x+2)
  have b := hf (x-2)
  have c := hf x
  ring_nf at a b c ⊢
  rw [a,b,c]
  ring

theorem centered_singleton {F : Test} (hf : mirror F) (p : ℝ) : step p F 0 = fair F 0 := by
  simp only [step, fair, zero_sub, zero_add, hf 1]
  ring

/-- Each pair stores its black probability at one label and its common
number of physical pivot positions. The other probability is its complement. -/
abbrev Pair := ℝ × ℕ

def full : List Pair → Test → Test
  | [], F => F
  | q::l, F => paired q.1 (full l F)

def removed : List Pair → Test → Test
  | [], _ => fun _ => 0
  | q::l, F => fun x => 2*(q.2:ℝ)*fair (full l F) x + paired q.1 (removed l F) x

def benchmark : ℕ → Test → Test
  | 0, F => F
  | k+1, F => fair (fair (benchmark k F))

def mass : List Pair → ℕ
  | [] => 0
  | q::l => 2*q.2+mass l

theorem benchmark_convex (k : ℕ) {F : Test} (hf : convex2 F) : convex2 (benchmark k F) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact step_convex (step_convex ih (by norm_num)) (by norm_num)

theorem full_mirror (l : List Pair) {F : Test} (hf : mirror F) : mirror (full l F) := by
  induction l with
  | nil => exact hf
  | cons q l ih => exact pair_mirror ih q.1

theorem removed_mirror (l : List Pair) {F : Test} (hf : mirror F) : mirror (removed l F) := by
  induction l with
  | nil => intro x; rfl
  | cons q l ih =>
      intro x
      simp only [removed, (fair_mirror (full_mirror l hf)) x, (pair_mirror ih q.1) x]

theorem fair_pair_commute (p : ℝ) (F : Test) : fair (paired p F) = paired p (fair F) := by
  unfold paired fair
  rw [commute (1/2) p, commute (1/2) (1-p)]

theorem full_upper (l : List Pair) (hp : ∀ q ∈ l, q.1 ∈ Set.Icc 0 1) {F : Test} (hf : convex2 F) :
    ∀ x, full l F x ≤ benchmark l.length F x := by
  induction l with
  | nil => intro x; rfl
  | cons q l ih =>
    have hq := hp q (by simp)
    have hq' : 1-q.1 ∈ Set.Icc 0 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have prev := ih (fun j hj => hp j (by simp [hj]))
    intro x
    exact (step_monotone hq (step_monotone hq' prev) x).trans (pair_compare (benchmark_convex _ hf) _ _)

theorem removed_upper (l : List Pair) (hp : ∀ q ∈ l, q.1 ∈ Set.Icc 0 1) {F : Test} (hf : convex2 F) :
    ∀ x, fair (removed l F) x ≤ (mass l:ℝ)*benchmark l.length F x := by
  have half : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  induction l with
  | nil => intro x; simp [removed, fair, step, mass]
  | cons q l ih =>
    intro x
    have hq := hp q (by simp)
    have hq' : 1-q.1 ∈ Set.Icc 0 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have tail := fun j (hj : j ∈ l) => hp j (by simp [hj])
    have ha := step_monotone half (step_monotone half (full_upper l tail hf)) x
    have hb := step_monotone hq (step_monotone hq' (ih tail)) x
    change paired q.1 (fair (removed l F)) x ≤ paired q.1 (fun z => (mass l : ℝ)*benchmark l.length F z) x at hb
    have scale : paired q.1 (fun z => (mass l : ℝ)*benchmark l.length F z) =
        fun z => (mass l : ℝ)*paired q.1 (benchmark l.length F) z := by simp only [paired, step_smul]
    rw [scale] at hb
    have hc := mul_le_mul_of_nonneg_left (pair_compare (benchmark_convex l.length hf) q.1 x)
      (by positivity : (0:ℝ) ≤ mass l)
    change fair (fun z => 2*(q.2:ℝ)*fair (full l F) z + paired q.1 (removed l F) z) x ≤ _
    change step (1/2) (fun z => 2*(q.2:ℝ)*fair (full l F) z + paired q.1 (removed l F) z) x ≤ _
    rw [step_add, step_smul]
    change 2*(q.2:ℝ)*fair (fair (full l F)) x + fair (paired q.1 (removed l F)) x ≤ _
    rw [fair_pair_commute]
    simp only [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, List.length_cons, benchmark]
    have hd := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(q.2:ℝ))
    linarith [hb.trans hc]

/-- All original-position pivots of complementary pairs plus one singleton,
with exact weights given by the source lengths. -/
theorem weighted_paired_owners (l : List Pair) (p : ℝ) (L : ℕ) (hp : ∀ q ∈ l, q.1 ∈ Set.Icc 0 1)
    {F : Test} (hc : convex2 F) (hm : mirror F) :
    (L:ℝ)* full l F 0 + step p (removed l F) 0 ≤
      ((L+mass l : ℕ):ℝ) * benchmark l.length F 0 := by
  rw [centered_singleton (removed_mirror l hm), Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (full_upper l hp hc _) (by positivity))
    (removed_upper l hp hc _)

end Shellsort.JK.Families.Parity

