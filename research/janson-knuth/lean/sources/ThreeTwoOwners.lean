import ThreeTwoParity

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Shellsort.JK.Families.ThreeTwo

/-- The number of slots in a physical residue class, before deleting the pivot. -/
def rows (n s : ℕ) := sourceTrialLength (n/3) (n%3) s

theorem other_card (n : ℕ) (s : Fin 3) : (otherSlots n s.val).card = n - rows n s.val := by
  have q := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin n => i.val%3=s.val)
  change (chainPositions n 3 s.val).card + (otherSlots n s.val).card = _ at q
  rw [actual_chain_length n 3 (by decide) s, Finset.card_fin] at q
  unfold rows
  omega

theorem sum_by_three (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f (i.val%3)) = ∑ s : Fin 3, (rows n s.val : ℝ)*f s.val := by
  let E := positionChainEquiv n 3 (by decide)
  calc
    _ = ∑ z : ChainCoordinate n 3, f z.1.val := Equiv.sum_comp E (fun z => f z.1.val)
    _ = _ := by
      unfold ChainCoordinate
      rw [Fintype.sum_sigma]
      simp [rows, nsmul_eq_mul]

def signedPay (k : ℕ) : ℝ := 2*|(k:ℝ)-1|-1

/-- For each original pivot position, the signed observed width has an
unconditional integral of one parity mode on the other two sources. -/
theorem signed_pivot {n : ℕ} (i : Fin n) :
    uniformAverage (fun p : RankPlacement n => signedPay (taggedSubsetArcCount 3 2 1 i (tagLowerState p i).val)) =
    ∫ t : ℝ in 0..1, sign (i.val%3) * (1-2*t)^(otherSlots n (i.val%3)).card := by
  rw [uniform_arc_physical_integral 2 2 1 i signedPay]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← physicalArc_threshold_law]
  have each (z : Fin n → Bool) : signedPay (taggedSubsetArcCount 3 2 1 i (fullBitsSubset i z)) =
      sign (i.val%3) * (-1:ℝ)^((otherSlots n (i.val%3)).filter (fun j => z j=true)).card := by
    rw [signedPay, physical_parity, full_bits_inter]
  simp_rw [each]
  unfold mean
  simp_rw [mul_left_comm (bernoulliVectorWeight t n _)]
  rw [← Finset.mul_sum]
  exact congrArg (fun v : ℝ => sign (i.val%3)*v) (parity_bits (otherSlots n (i.val%3)) t)

/-- For n mod 3 = 1 the unpaired owner source is the long one. -/
def outstanding (n : ℕ) : ℕ := n/3 + if n%3=1 then 1 else 0

/-- Each surviving mode has even degree, regardless of the raggedness of the source lengths. -/
def pairs (n : ℕ) : ℕ := n/3 + if n%3=2 then 1 else 0

theorem aggregate (n : ℕ) (y : ℝ) :
    (∑ i : Fin n, sign (i.val%3) * y^(otherSlots n (i.val%3)).card) =
      -(outstanding n : ℝ) * y^(2*pairs n) := by
  have cf (i : Fin n) : (otherSlots n (i.val%3)).card = n-rows n (i.val%3) :=
    other_card n ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
  simp_rw [cf]
  rw [sum_by_three n (fun s => sign s * y^(n-rows n s)), Fin.sum_univ_three]
  set m := n/3
  have eq := Nat.mod_add_div n 3
  have hm : m = n/3 := rfl
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h | h | h
  · have ex : n - m = 2*m := by omega
    simp [rows, sourceTrialLength, sign, h, outstanding, pairs, ←hm, ex]
  · have ex : n - (m+1) = 2*m := by omega
    simp [rows, sourceTrialLength, sign, h, outstanding, pairs, ←hm, ex]
    ring
  · have ex : n-m = 2*(m+1) := by omega
    simp [rows, sourceTrialLength, sign, h, outstanding, pairs, ←hm, ex]

end Shellsort.JK.Families.ThreeTwo

