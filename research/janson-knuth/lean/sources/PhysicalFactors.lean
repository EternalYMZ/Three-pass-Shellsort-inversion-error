import PhaseTransport

/-! Independent characteristic factors of the actual marked physical sources. -/
noncomputable section
namespace Shellsort.JK.Mode
open Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g]

/-- Real version of the count difference for P01's real binomial payoff. -/
def realDifference (f : ℕ → ℝ) (j : ℕ) : ℝ := f (j+1)-f j

private theorem difference_iterate_ofReal (d : ℕ) (f : ℕ → ℝ) :
    (difference^[d]) (fun j => (f j : ℂ)) = fun j => (((realDifference^[d]) f) j : ℂ) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have hs : difference (fun j => (f j : ℂ)) = fun j => (realDifference f j : ℂ) := by
      funext j
      simp [difference, realDifference]
    rw [Function.iterate_succ_apply, hs, ih]
    rfl

/-- Exact coefficient with the paper's real Bin(n-d,ell/g) expectation and
the physical arc at coprime gap h. The integer-center payoff is one instance. -/
theorem physical_marked_count_fourier {n : ℕ} (h ell : ℕ) (hc : Nat.Coprime h g) (hl : ell ≤ g)
    (k : Fin (n+1) → ZMod g) (o : Fin (n+1)) (f : ℕ → ℝ) :
    let H := physicalMask (g := g) h ell
    let v := fun i => k (o.succAbove i)
    let d := activeCount v
    productCoeff k (markedPayoff o H (fun j => (f j : ℂ))) =
      if (∑ i, k i)=0 then
        (∏ i, if v i=0 then 1 else hitMode H (v i)) *
          (trialExpectation (List.replicate (n-d) ((ell : ℝ)/g)) ((realDifference^[d]) f) : ℂ)
      else 0 := by
  dsimp only
  rw [marked_count_fourier, physicalMask_zero_mode h ell hc hl, difference_iterate_ofReal]
  have castP : (ell : ℂ)/g = (((ell : ℝ)/g : ℝ) : ℂ) := by simp
  rw [castP, countTrial_iterate_real]

/-- This coordinate map omits precisely the physical slot containing the
marked item, even when long and short chains are mixed. -/
def sourceEndpoint {n h : ℕ} (hh : 0 < h) (i : Fin n) (s : Fin h)
    (a : Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool) : ZMod g :=
  ((s.val + h * (∑ v, if (positionChainEquiv n h hh).symm ⟨s,v⟩ ≠ i ∧ a v=true
    then 1 else 0) : ℕ) : ZMod g)

omit [NeZero g] in
private theorem sourceEndpoint_chainBits {n h : ℕ} (hh : 0 < h) (i : Fin n) (z : Fin n → Bool)
    (s : Fin h) : (taggedPhase (fullBitsSubset i z) s : ZMod g) =
      sourceEndpoint hh i s (chainBits hh z s) := by
  simp only [taggedPhase, sourceEndpoint, fullBits_chain_count hh i z s]

private theorem bitWeight_as_sources {n h : ℕ} (hh : 0<h) (t : ℝ) (z : Fin n → Bool) :
    bernoulliVectorWeight t n z = ∏ s : Fin h, sourceCoordinateWeight h (n/h) (n%h) t s
      (chainBits hh z s) := by
  change (∏ a : Fin n, bernoulliWeight t (z a)) =
    ∏ s : Fin h, ∏ v : Fin (sourceTrialLength (n/h) (n%h) s.val), bernoulliWeight t (chainBits hh z s v)
  calc
    _ = ∏ c : ChainCoordinate n h, bernoulliWeight t (z ((positionChainEquiv n h hh).symm c)) :=
      (Equiv.prod_comp (positionChainEquiv n h hh).symm _).symm
    _ = _ := Fintype.prod_sigma _

/-- The joint positive character on original threshold bits factors over
the true chains. Its owner endpoint automatically removes the pivot bit. -/
theorem physical_character_factor {n h : ℕ} (hh : 0<h) (i : Fin n) (t : ℝ) (k : Fin h → ZMod g) :
    (∑ z : Fin n → Bool, (bernoulliVectorWeight t n z : ℂ) *
      ∏ s, stdAddChar (taggedPhase (fullBitsSubset i z) s*k s)) =
      ∏ s, ∑ a : Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool,
        (sourceCoordinateWeight h (n/h) (n%h) t s a : ℂ) * stdAddChar (sourceEndpoint hh i s a*k s) := by
  let term (s : Fin h) (a : Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool) :=
    (sourceCoordinateWeight h (n/h) (n%h) t s a : ℂ) * stdAddChar (sourceEndpoint hh i s a*k s)
  calc
    _ = ∑ z : Fin n → Bool, ∏ s, term s (chainBits hh z s) := by
      apply sum_congr rfl
      intro z _
      simp only [term, prod_mul_distrib, bitWeight_as_sources hh t z, Complex.ofReal_prod,
        sourceEndpoint_chainBits hh i z]
    _ = ∑ a : (∀ s : Fin h, Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool), ∏ s, term s (a s) :=
      Equiv.sum_comp (positionBitsEquiv n h hh) (fun a => ∏ s, term s (a s))
    _ = _ := (Fintype.prod_sum term).symm

/-- All source factors of the exact physical threshold payoff, for arbitrary
array size, arbitrary gap count, and every real threshold. -/
theorem physicalArcAtThreshold_product_fourier {n N : ℕ} (ell : ℕ) (i : Fin n) (t : ℝ) (f : ℕ → ℝ) :
    let h := N+1
    let o : Fin h := ⟨i.val%h, Nat.mod_lt _ (Nat.succ_pos N)⟩
    let F := markedPayoff o (physicalMask (g := g) h ell) (fun j => (f j : ℂ))
    (physicalArcAtThreshold N g ell i t f : ℂ) = ∑ k : Fin h → ZMod g, productCoeff k F *
      ∏ s, ∑ a : Fin (sourceTrialLength (n/h) (n%h) s.val) → Bool,
        (sourceCoordinateWeight h (n/h) (n%h) t s a : ℂ) *
        stdAddChar (sourceEndpoint (Nat.succ_pos N) i s a*k s) := by
  dsimp only
  rw [physicalArcAtThreshold_fourier (g := g)]
  simp_rw [physical_character_factor (Nat.succ_pos N) i t]

end Shellsort.JK.Mode
end

