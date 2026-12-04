import ParityTerminal
import ThreeTwoTerminal

noncomputable section
open Finset
open scoped BigOperators Interval
namespace Shellsort.JK.Families.Parity
open Shellsort.JK.Certified.Parity

private theorem pair_degenerate (F : Test) {p : ℝ} (hp : p=0 ∨ p=1) : paired p F = F := by
  funext x
  rcases hp with rfl | rfl <;> simp [paired,step]

private theorem deterministic_deletions (l : List Pair) (F : Test)
    (hp : ∀ q∈l, q.1=0 ∨ q.1=1) :
    full l F = F ∧ removed l F = fun x => (mass l:ℝ)*fair F x := by
  induction l with
  | nil => simp [full,removed,mass]
  | cons q l ih =>
    obtain ⟨complete,deleted⟩ := ih (fun u hu => hp u (by simp [hu]))
    have hq := hp q (by simp)
    constructor
    · simp only [full,complete,pair_degenerate F hq]
    · funext x
      simp only [removed,complete,pair_degenerate _ hq,deleted,mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring

private theorem mem_flatten (l : List Pair) {q : Pair} (hq : q∈l) : q∈flatten l := by
  induction l with
  | nil => simp at hq
  | cons z l ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · simp [flatten]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h))

private theorem black_zero (n h s : ℕ) : black n h s 0=0 ∨ black n h s 0=1 := by
  have sg : (-1:ℝ)^s=1 ∨ (-1:ℝ)^s= -1 := by
    induction s with
    | zero => left; norm_num
    | succ k ih => rcases ih with he | he <;> rw [pow_succ,he] <;> norm_num
  rcases sg with he | he <;> simp [black,he]

private theorem raw_endpoint (n r : ℕ) :
    let h := 2*r+1
    rawDeleted (gather (source n h (fun s => black n h s 0)) 0 h) (fun x => |x|) 0 ≤ n := by
  let h := 2*r+1
  let f := source n h (fun s => black n h s 0)
  let R := n%h
  have hh : 0<h := Nat.succ_pos _
  have rep (s : ℕ) (_hs : s+1<h) (hv : s+1<R ↔ s<R) : f (s+1) = complement (f s) := by
    apply Prod.ext (adjacent_black n h s 0 hv)
    exact adjacent_lengths n h s hv
  have atZero (s : ℕ) (_ : s<h) := black_mem n h s 0 (Set.left_mem_Icc.mpr zero_le_one)
  obtain ⟨q,ps,perm,_num,_ok⟩ := pack_ragged f r R (Nat.mod_lt n hh).le rep atZero
  have all (v : Pair) (hv : v∈ps) : v.1=0 ∨ v.1=1 := by
    have hm := perm.mem_iff.mpr (List.mem_cons_of_mem q (mem_flatten ps hv))
    rw [gather_ofFn] at hm
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    rw [←hi]
    exact black_zero n h _
  obtain ⟨complete,deleted⟩ := deterministic_deletions ps (fun x => |x|) all
  have w := weight_perm perm
  rw [physical_weight n h hh, weight,weight_flatten] at w
  change rawDeleted (gather f 0 h) (fun x => |x|) 0 ≤ (n:ℝ)
  rw [rawDeleted_perm perm,rawDeleted,rawFull_flatten,rawDeleted_flatten,complete,deleted,step_smul]
  have one : step q.1 (fair (fun x => |x|)) 0 = 1 := by
    norm_num [fair,step]
  change (q.2:ℝ)*|(0:ℝ)|+(mass ps:ℝ) * step q.1 (fair (fun x => |x|)) 0 ≤ n
  rw [one]
  simp
  omega

/-- At threshold zero all complete pairs have deterministic sum; at most half a
unit of physical charge per input slot survives even after deleting one owner. -/
theorem arc_endpoint_half (n r : ℕ) :
    (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i 0 (fun k => |(k:ℝ)-r|)) ≤ (n:ℝ)/2 := by
  let h := 2*r+1
  let p (s : ℕ) := black n h s 0
  have bd := raw_endpoint n r
  dsimp only at bd
  rw [gather_ofFn] at bd
  simp only [zero_add] at bd
  rw [all_deleted_means] at bd
  have re : ((2*r:ℕ):ℝ)/2 = r := by push_cast; ring
  rw [re] at bd
  let score (o : Fin h) := mean (productWeight (fun j : Fin (2*r) =>
    bernoulliWeight (p (o.succAbove j).val))) (fun z => |(bitCount z:ℝ)-r|)
  change (∑ o : Fin h, (lengthAt n h o.val:ℝ)*(2*score o)) ≤ n at bd
  rw [physical_arc_sum]
  change (∑ o : Fin h, (lengthAt n h o.val:ℝ)*score o) ≤ (n:ℝ)/2
  have e : (∑ o : Fin h, (lengthAt n h o.val:ℝ)*(2*score o)) =
      2* ∑ o : Fin h, (lengthAt n h o.val:ℝ)*score o := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [e] at bd
  linarith

/-- Four fair Bernoulli bits have centered absolute mean 3/4; adjoining fair
pairs increases the expectation of this convex observable. -/
theorem three_quarters_le_reference {r : ℕ} (hr : 2≤r) :
    3/4 ≤ referenceArc (2*r+1) 2 1 := by
  have step_le (k : ℕ) : benchmark k (fun x => |x|) 0 ≤ benchmark (k+1) (fun x => |x|) 0 := by
    let F := benchmark k (fun x => |x|)
    have b := pair_compare (benchmark_convex k abs_convex) 0 0
    rw [pair_degenerate F (Or.inl rfl)] at b
    exact b
  have base : benchmark 2 (fun x => |x|) 0 = 3/2 := by norm_num [benchmark,fair,step]
  have m := monotone_nat_of_le_succ step_le hr
  rw [base,fair_as_reference] at m
  linarith

/-- For every odd first gap at least five and every positive length, the
reference strictly exceeds the uniform mean of the executed final pass. -/
theorem strict_odd_two {n r : ℕ} (hn : 0<n) (hr : 2≤r) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) <
      n*psi (2*r+1) 2 := by
  let arc (i : Fin n) (t : ℝ) := physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)
  have cont (i : Fin n) : Continuous (arc i) := physical_arc_continuous r i
  have integrated : (∑ i : Fin n, observedArc (2*r+1) 2 1 i) = ∫ t : ℝ in 0..1, ∑ i, arc i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable 0 1)]
    apply sum_congr rfl
    intro i _
    unfold observedArc
    rw [show (2*r+1)*1/2=r by omega]
    exact uniform_arc_physical_integral (2*r) 2 1 i (fun k => |(k:ℝ)-r|)
  have csum : Continuous (fun t => ∑ i, arc i t) := by fun_prop
  have endpoint : (∑ i, arc i 0) < (n:ℝ)*referenceArc (2*r+1) 2 1 := by
    have lo := mul_le_mul_of_nonneg_left (three_quarters_le_reference hr) (Nat.cast_nonneg n (α := ℝ))
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (arc_endpoint_half n r).trans_lt
    linarith
  have U := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t => ∑ i, arc i t) (g := fun _ => (n:ℝ)*referenceArc (2*r+1) 2 1)
    (a := (0:ℝ)) (b := 1) zero_lt_one csum.continuousOn continuousOn_const
    (fun t ht => odd_two_arc_bound n r t ⟨ht.1.le,ht.2⟩) ⟨0,Set.left_mem_Icc.mpr zero_le_one,endpoint⟩
  rw [intervalIntegral.integral_const, sub_zero, one_smul, ←integrated] at U
  have odd : Nat.Coprime (2*r+1) 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have e := two_mul_lastCost_error (n:=n) (h:=2*r+1) (g:=2) (by omega) (by decide) odd
  have widths : (range 2).erase 0 = {1} := by decide
  simp only [widths,sum_singleton,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  linarith

/-- Positive lengths and odd gaps at least three have one exceptional equality. -/
theorem equality_odd_two {n r : ℕ} (hn : 0<n) (hr : 1≤r) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) =
      n*psi (2*r+1) 2 ↔ r=1 ∧ n=2 := by
  by_cases is_one : r=1
  · subst r
    change _ = (n:ℝ)*psi 3 2 ↔ 1=1 ∧ n=2
    simp only [true_and, ThreeTwo.equality_lengths hn]
  · have s := strict_odd_two hn (show 2≤r by omega)
    simp only [ne_of_lt s, is_one, false_and]

/-- Equality classification extends to the empty input and the redundant
first gap one, both of which have zero cost and zero total reference. -/
theorem equality_all_two (n r : ℕ) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) =
      n*psi (2*r+1) 2 ↔ n=0 ∨ r=0 ∨ (r=1 ∧ n=2) := by
  let F (p : RankPlacement n) : ℝ :=
    gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide)
  have low : 0≤uniformAverage F := uniformAverage_nonneg _ (fun p => Nat.cast_nonneg _)
  have high := sign_odd_two n r
  change uniformAverage F ≤ (n:ℝ)*psi (2*r+1) 2 at high
  change uniformAverage F = (n:ℝ)*psi (2*r+1) 2 ↔ _
  by_cases hn : n=0
  · have v : (n:ℝ)*psi (2*r+1) 2=0 := by simp [hn]
    rw [v] at high ⊢
    exact iff_of_true (le_antisymm high low) (Or.inl hn)
  by_cases hr : r=0
  · have v : referenceArc 1 2 1 = 0 := by
      rw [referenceArc_eq_binomial_sum]
      norm_num [Finset.sum_range_succ]
    have z : psi 1 2 = 0 := by
      have widths : (range 2).erase 0 = {1} := by decide
      simp [psi,widths,v]
    have v' : (n:ℝ)*psi (2*r+1) 2=0 := by simp [hr,z]
    rw [v'] at high ⊢
    exact iff_of_true (le_antisymm high low) (Or.inr (Or.inl hr))
  · have e := equality_odd_two (n:=n) (r:=r) (by omega) (by omega)
    simpa [hn,hr,F] using e

/-- Every strictly descending positive gap word (h,2,1) has strict signed
slack on every legal length. -/
theorem strict_legal_two {n h : ℕ} (hn : h<n) (hh : 2<h) (hc : Nat.Coprime h 2) :
    uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) 2) 1 (by decide) : ℝ)) < n*psi h 2 := by
  obtain ⟨r,rfl⟩ := Nat.coprime_two_right.mp hc
  apply lt_of_le_of_ne (sign_odd_two n r)
  intro e
  have bad := (equality_odd_two (n:=n) (r:=r) (by omega) (by omega)).mp e
  omega

end Shellsort.JK.Families.Parity
end
