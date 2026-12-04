import PhysicalFactors

/-! Closed characteristic functions for the short, long and marked physical sources. -/
noncomputable section
namespace Shellsort.JK.Mode
open Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g]

/-- Exactly one bit is discarded in the marked source; all other bits in
each true chain contribute to the endpoint. -/
theorem retained_physical_bits {n h : ℕ} (hh : 0<h) (i : Fin n) (s : Fin h) :
    (univ.filter (fun v : Fin (sourceTrialLength (n/h) (n%h) s.val) =>
      (positionChainEquiv n h hh).symm ⟨s,v⟩ ≠ i)).card =
      sourceTrialLength (n/h) (n%h) s.val - (if s=((positionChainEquiv n h hh) i).1 then 1 else 0) := by
  let e := positionChainEquiv n h hh
  by_cases hs : s=(e i).1
  · subst s
    have eqset : (univ.filter (fun v : Fin (sourceTrialLength (n/h) (n%h) (e i).1.val) =>
        e.symm ⟨(e i).1,v⟩ ≠ i)) = univ.erase (e i).2 := by
      ext v
      simpa using not_congr (owner_coordinate_eq_iff hh i v)
    change (univ.filter (fun v => e.symm ⟨(e i).1,v⟩ ≠ i)).card = _ 
    rw [eqset, card_erase_of_mem (mem_univ _)]
    simp [e]
  · have no (v : Fin (sourceTrialLength (n/h) (n%h) s.val)) : e.symm ⟨s,v⟩ ≠ i := by
      intro hbad
      have h := congrArg (fun x => (e x).1) hbad
      exact hs (by simpa using h)
    change (univ.filter (fun v => e.symm ⟨s,v⟩ ≠ i)).card = _ - (if s=(e i).1 then 1 else 0)
    simp [no, hs]

/-- Characteristic function of the physical endpoint in one source. The
length and the pivot deletion are the exact array quantities. -/
theorem source_character_binomial {n h : ℕ} (hh : 0<h) (i : Fin n) (s : Fin h) (t : ℝ) (k : ZMod g) :
    (∑ a : Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool,
      (sourceCoordinateWeight h (n/h) (n%h) t s a : ℂ) * stdAddChar (sourceEndpoint hh i s a*k)) =
      stdAddChar ((s.val : ZMod g)*k) *
        (1-(t : ℂ)+(t : ℂ)*stdAddChar ((h : ZMod g)*k)) ^
          (sourceTrialLength (n/h) (n%h) s.val -
            (if s=((positionChainEquiv n h hh) i).1 then 1 else 0)) := by
  let L := sourceTrialLength (n/h) (n%h) s.val
  let keep (v : Fin L) := (positionChainEquiv n h hh).symm ⟨s,v⟩ ≠ i
  let point (v : Fin L) (b : Bool) : ZMod g := if keep v ∧ b=true then (h : ZMod g)*k else 0
  let part (v : Fin L) (b : Bool) := (bernoulliWeight t b : ℂ)*stdAddChar (point v b)
  let factor := 1-(t : ℂ)+(t : ℂ)*stdAddChar ((h : ZMod g)*k)
  have char (a : Fin L → Bool) : stdAddChar (sourceEndpoint hh i s a*k) =
      stdAddChar ((s.val : ZMod g)*k) * ∏ v, stdAddChar (point v (a v)) := by
    have factors : sourceEndpoint hh i s a*k = (s.val : ZMod g)*k + ∑ v, point v (a v) := by
      unfold sourceEndpoint
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, add_mul, mul_sum, sum_mul]
      congr 1
      apply sum_congr rfl
      intro v _
      by_cases on : keep v ∧ a v=true
      · simp [point, keep] at on ⊢
      · change _ = (if keep v ∧ a v=true then _ else _)
        simp only [keep] at on
        simp [keep, on]
    rw [factors, AddChar.map_add_eq_mul, character_product]
  have row (v : Fin L) : (∑ b, part v b) = if keep v then factor else 1 := by
    by_cases hv : keep v
    · simp [part, point, bernoulliWeight, hv, factor, add_comm]
    · simp [part, point, bernoulliWeight, hv]
  have total : (∏ v : Fin L, if keep v then factor else 1) =
      factor ^ (sourceTrialLength (n/h) (n%h) s.val -
        (if s=((positionChainEquiv n h hh) i).1 then 1 else 0)) := by
    rw [← prod_filter, prod_const]
    exact congrArg (fun m : ℕ => factor^m) (retained_physical_bits hh i s)
  calc
    _ = stdAddChar ((s.val : ZMod g)*k) * ∑ a : Fin L → Bool, ∏ v, part v (a v) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [char]
      change ((∏ v, bernoulliWeight t (a v) : ℝ) : ℂ) * _ = _
      simp only [Complex.ofReal_prod, part, prod_mul_distrib]
      ring
    _ = _ := by rw [← Fintype.prod_sum, show (∏ v, ∑ b, part v b) = ∏ v, if keep v then factor else 1 from
        prod_congr rfl (fun v _ => row v), total]

/-- Exact Fourier expansion of the original physical threshold cost with
closed physical source multipliers. This statement includes the owner phase,
short and long chains and arbitrary N, g and ell. -/
theorem physicalArcAtThreshold_exact_series {n N : ℕ} (ell : ℕ) (i : Fin n) (t : ℝ) (f : ℕ → ℝ) :
    let h := N+1
    let o : Fin h := ⟨i.val%h,Nat.mod_lt _ (Nat.succ_pos N)⟩
    let F := markedPayoff o (physicalMask (g := g) h ell) (fun j => (f j : ℂ))
    (physicalArcAtThreshold N g ell i t f : ℂ) = ∑ k : Fin h → ZMod g, productCoeff k F *
      ∏ s, stdAddChar ((s.val : ZMod g)*k s) *
        (1-(t : ℂ)+(t : ℂ)*stdAddChar ((h : ZMod g)*k s)) ^
          (sourceTrialLength (n/h) (n%h) s.val - (if s=o then 1 else 0)) := by
  dsimp only
  rw [physicalArcAtThreshold_product_fourier (g := g)]
  simp_rw [source_character_binomial]
  rfl

/-- The uniform-permutation mean of the actual tagged arc payoff equals the
integral of the finite series. The physical threshold identity supplies the
true input law and avoids interchanging an integral with any infinite series. -/
theorem uniform_arc_exact_series {n N : ℕ} (ell : ℕ) (i : Fin n) (f : ℕ → ℝ) :
    let h := N+1
    let o : Fin h := ⟨i.val%h,Nat.mod_lt _ (Nat.succ_pos N)⟩
    let F := markedPayoff o (physicalMask (g := g) h ell) (fun j => (f j : ℂ))
    uniformAverage (fun p : RankPlacement n =>
      f (taggedSubsetArcCount h g ell i (tagLowerState p i).val)) =
      ∫ t : ℝ in 0..1, (∑ k : Fin h → ZMod g, productCoeff k F *
        ∏ s, stdAddChar ((s.val : ZMod g)*k s) *
          (1-(t : ℂ)+(t : ℂ)*stdAddChar ((h : ZMod g)*k s)) ^
            (sourceTrialLength (n/h) (n%h) s.val - (if s=o then 1 else 0))).re := by
  dsimp only
  rw [uniform_arc_physical_integral]
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg Complex.re (physicalArcAtThreshold_exact_series (g := g) ell i t f)

end Shellsort.JK.Mode
end

