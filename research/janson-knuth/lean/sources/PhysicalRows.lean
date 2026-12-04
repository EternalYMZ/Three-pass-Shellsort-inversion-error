import RaggedOwners
import JKSign.Physical

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families.Parity

def source (n h : ℕ) (p : ℕ → ℝ) (s : ℕ) : Pair :=
  (p s, sourceTrialLength (n/h) (n%h) s)

theorem gather_ofFn (f : ℕ → Pair) (a n : ℕ) :
    gather f a n = List.ofFn (fun i : Fin n => f (a+i.val)) := by
  induction n generalizing a with
  | zero => simp [gather]
  | succ n ih =>
    rw [List.ofFn_succ, gather, ih]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 2
    funext i
    congr 1
    omega

theorem weight_gather (f : ℕ → Pair) (a n : ℕ) :
    weight (gather f a n) = ∑ i : Fin n, (f (a+i.val)).2 := by
  induction n generalizing a with
  | zero => simp [gather,weight]
  | succ n ih =>
    rw [gather, weight, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+1+i.val=a+(i.val+1) by omega]

theorem physical_weight (n h : ℕ) (hh : 0 < h) (p : ℕ → ℝ) :
    weight (gather (source n h p) 0 h) = n := by
  rw [weight_gather]
  simp only [zero_add,source]
  have e := Fintype.card_congr (positionChainEquiv n h hh)
  unfold ChainCoordinate at e
  simpa only [Fintype.card_sigma, Fintype.card_fin] using e.symm

theorem raw_length_bound (n r : ℕ) (p : ℕ → ℝ)
    (bounds : ∀ s, s < 2*r+1 → p s ∈ Set.Icc 0 1)
    (adj : ∀ s, s+1 < 2*r+1 →
      sourceTrialLength (n/(2*r+1)) (n%(2*r+1)) s =
        sourceTrialLength (n/(2*r+1)) (n%(2*r+1)) (s+1) → p (s+1)=1-p s) :
    rawDeleted (gather (source n (2*r+1) p) 0 (2*r+1)) (fun x => |x|) 0 ≤
      (n:ℝ)*benchmark r (fun x => |x|) 0 := by
  let h := 2*r+1
  let R := n%h
  have hh : 0<h := by dsimp [h]; omega
  have rep (s : ℕ) (hs : s+1<h) (hv : s+1<R ↔ s<R) :
      source n h p (s+1) = complement (source n h p s) := by
    have len : sourceTrialLength (n/h) R s = sourceTrialLength (n/h) R (s+1) := by
      simp only [sourceTrialLength, hv]
    exact Prod.ext (adj s hs len) len.symm
  obtain ⟨q,ps,perm,num,ok⟩ := pack_ragged (source n h p) r R (Nat.mod_lt n hh).le rep bounds
  have e := raw_paired_bound q ps perm ok abs_convex abs_mirror
  change rawDeleted (gather (source n h p) 0 h) (fun x => |x|) 0 ≤
    (weight (gather (source n h p) 0 h):ℝ)*benchmark ps.length (fun x => |x|) 0 at e
  rw [physical_weight n h hh p,num] at e
  exact e

/-- Full fair row polynomial for independent source bits. Its single integer
state is the sum of plus/minus-one labels. -/
def signedSum {m : ℕ} (z : Fin m → Bool) : ℝ := ∑ i, if z i then (1:ℝ) else -1

theorem signedSum_as_count {m : ℕ} (z : Fin m → Bool) :
    signedSum z = 2*(bitCount z : ℝ) - m := by
  unfold signedSum bitCount
  push_cast
  rw [Finset.mul_sum]
  have id : (m:ℝ) = ∑ _ : Fin m, (1:ℝ) := by simp
  rw [id, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases z i <;> norm_num

def tupleFull {m : ℕ} (p : Fin m → ℝ) (F : Test) (x : ℝ) : ℝ :=
  mean (productWeight fun i => bernoulliWeight (p i)) (fun z => F (x+signedSum z))

theorem tupleFull_succ {m : ℕ} (p : Fin (m+1) → ℝ) (F : Test) (x : ℝ) :
    tupleFull p F x = step (p 0) (tupleFull (fun i => p i.succ) F) x := by
  let f := fun b : Bool => if b then (1:ℝ) else -1
  have weights (b : Bool) (z : Fin m → Bool) :
      productWeight (fun i => bernoulliWeight (p i)) (Fin.cons b z) =
      bernoulliWeight (p 0) b * productWeight (fun i => bernoulliWeight (p i.succ)) z := by
    simp [productWeight, Fin.prod_univ_succ]
  have sum (b : Bool) (z : Fin m → Bool) : signedSum (Fin.cons b z) = f b + signedSum z := by
    simp [signedSum, Fin.sum_univ_succ, f]
  change (∑ z, productWeight (fun i => bernoulliWeight (p i)) z * F (x+signedSum z)) = _
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, weights, sum, Fintype.sum_bool,
    bernoulliWeight, Bool.false_eq_true, ite_false, ite_true, f]
  simp only [← add_assoc, ← sub_eq_add_neg, mul_assoc, ← Finset.mul_sum]
  rw [add_comm]
  rfl

theorem rawFull_ofFn {m : ℕ} (s : Fin m → Pair) (F : Test) (x : ℝ) :
    rawFull (List.ofFn s) F x = tupleFull (fun i => (s i).1) F x := by
  induction m generalizing x with
  | zero => simp [tupleFull, rawFull, signedSum, mean, productWeight]
  | succ m ih =>
    rw [List.ofFn_succ, rawFull, tupleFull_succ]
    unfold step
    rw [ih, ih]

end Shellsort.JK.Families.Parity

