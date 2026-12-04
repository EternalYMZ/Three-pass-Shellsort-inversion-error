import PhysicalSubset

/-! Exact natural-number cross multiplication for the actual Janson–Knuth sign. -/
noncomputable section
namespace Shellsort.JK.Certified
open scoped BigOperators
open Finset MeasureTheory

/-- Integer reward over all true lower sets, with their exact permutation-fibre sizes. -/
def permutationNumerator (n h g : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ B ∈ (others i).powerset,
    B.card.factorial * (n-1-B.card).factorial * pivotReward h g i B

/-- Natural numerator of the binomial reference at denominator g^(h-1), before division by 2. -/
def referenceNumerator (h g : ℕ) : ℕ :=
  ∑ ell ∈ (range g).erase 0, ∑ k ∈ range (h-1+1),
    BernQuad.countNumerator (h-1) g ell k * Nat.dist k (h*ell/g)

theorem actualCost_factorial (n h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) :
    2*actualCost n h g = (permutationNumerator n h g : ℝ)/n.factorial := by
  rw [actualCost_pivot_sum n h g hh hg hc]
  unfold permutationNumerator
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  let F (B : Finset (Fin n)) := ((B.card.factorial : ℝ)*(n-1-B.card).factorial/n.factorial) *
    (pivotReward h g i B : ℝ)
  calc
    _ = ∑ B : TaggedSubset i, F B.val :=
      uniform_tagged_state_mean i (fun B => (pivotReward h g i B.val : ℝ))
    _ = ∑ B ∈ (others i).powerset, F B := sum_tagged_powerset i F
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro B _
      unfold F
      ring

theorem referenceArc_integer (h g ell : ℕ) (hg : 0<g) (hl : ell ≤ g) :
    referenceArc h g ell = ((∑ k ∈ range (h-1+1),
      BernQuad.countNumerator (h-1) g ell k * Nat.dist k (h*ell/g) : ℕ):ℝ) / (g:ℝ)^(h-1) := by
  rw [referenceArc_eq_binomial_sum]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  let j : Fin (h-1+1) := ⟨k, mem_range.mp hk⟩
  have hq := BernQuad.binomialLaw_rational (h-1) g ell hg hl j
  change ((h-1).choose k : ℝ) * ((ell:ℝ)/g)^k * (1-(ell:ℝ)/g)^(h-1-k) =
    (BernQuad.countNumerator (h-1) g ell k : ℝ)/(g:ℝ)^(h-1) at hq
  rw [hq, cast_count_dist]
  ring

theorem psi_integer (h g : ℕ) (hg : 0<g) :
    2 * psi h g = (referenceNumerator h g : ℝ)/(g:ℝ)^(h-1) := by
  unfold psi referenceNumerator
  rw [show ∀ z : ℝ, 2*(z/2) = z by intro z; ring]
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro ell h
  exact referenceArc_integer _ _ _ hg (mem_range.mp (mem_erase.mp h).2).le

/-- Necessary and sufficient finite, integral test for the actual uniform permutation cost. -/
theorem actual_le_iff_naturals (n h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) :
    actualCost n h g ≤ n * psi h g ↔
      permutationNumerator n h g * g^(h-1) ≤ n * referenceNumerator h g * n.factorial := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow : (0:ℝ) < (g:ℝ)^(h-1) := pow_pos (by exact_mod_cast hg) _
  calc
    _ ↔ 2*actualCost n h g ≤ n*(2*psi h g) := by constructor <;> intro z <;> linarith
    _ ↔ _ := by
      rw [actualCost_factorial n h g hh hg hc, psi_integer h g hg, ← mul_div_assoc,
        div_le_div_iff₀ hf hpow]
      exact_mod_cast Iff.rfl

/-- Strict sign is equally decidable; equality is allowed by the conjecture. -/
theorem actual_lt_iff_naturals (n h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) :
    actualCost n h g < n * psi h g ↔
      permutationNumerator n h g * g^(h-1) < n * referenceNumerator h g * n.factorial := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow : (0:ℝ) < (g:ℝ)^(h-1) := pow_pos (by exact_mod_cast hg) _
  calc
    _ ↔ 2*actualCost n h g < n*(2*psi h g) := by constructor <;> intro z <;> linarith
    _ ↔ _ := by
      rw [actualCost_factorial n h g hh hg hc, psi_integer h g hg, ← mul_div_assoc,
        div_lt_div_iff₀ hf hpow]
      exact_mod_cast Iff.rfl

/-- In the prior quadrature error theorem the Bernstein representation is now derived
from this very permutation cost and the actual lower-key subsets. -/
theorem actual_quadrature_error {ν : Type*} [Fintype ν] (n h g N : ℕ)
    (hn : 0<n) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) (hd : n-1 ≤ N)
    (w node : ν → ℝ) (hw : ∑ v, w v = 1) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ (i : Fin n) (B : Finset (Fin n)), i ∉ B → (pivotReward h g i B : ℝ) ≤ K) :
    |2*actualCost n h g/((n:ℝ)*g) - ∑ v, w v * thresholdCost n h g (node v)| ≤
      K/g * BernQuad.excess (BernQuad.quadLaw N w node) (BernQuad.uniformLaw N) := by
  rw [normalized_actual_integral n h g hh hg hc]
  simp_rw [thresholdCost_bernstein n h g hn hg]
  exact BernQuad.highest_degree_quadrature_error N (n-1) hd w node hw (coefficient n h g)
    (K/g) (div_nonneg hK0 (Nat.cast_nonneg _)) (coefficient_nonneg _ _ _)
    (coefficient_le_of_pivot n h g hn hg K hK)

/-- Same source-coordinate expectation used by P01's physical endpoint Fourier factorization
and the positive-arithmetic evaluator. -/
theorem slotThreshold_sourceArcs {n : ℕ} (m g : ℕ) (i : Fin n) (t : ℝ) :
    slotThreshold (m+1) g i t = ∑ ell ∈ (range g).erase 0,
      physicalArcAtThreshold m g ell i t (fun j => |(j:ℝ)-(((m+1)*ell/g:ℕ):ℝ)|) := by
  let F (z : {j : Fin n // j ≠ i} → Bool) :=
    (pivotReward (m+1) g i (subsetOfBits i z) : ℝ)
  change mean _ F = _
  rw [← bernoulli_mean_add_dummy i t F]
  change mean (bernoulliVectorWeight t n) (fun z => (pivotReward (m+1) g i (fullBitsSubset i z) : ℝ)) = _
  simp_rw [cast_pivotReward]
  unfold mean
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ell _
  exact physicalArc_threshold_law m g ell i t (fun j => |(j:ℝ)-(((m+1)*ell/g:ℕ):ℝ)|)

/-- Natural numerator of the true threshold cost at the rational node a/D. The binomial
coefficient cancels against the denominator of the within-rank average. -/
def nodeNumerator (n h g D a : ℕ) : ℕ :=
  ∑ k ∈ range (n-1+1), a^k * (D-a)^(n-1-k) * rankTotal n h g k

theorem thresholdCost_rational (n h g D a : ℕ)
    (hn : 0<n) (hg : 0<g) (hD : 0<D) (ha : a ≤ D) :
    thresholdCost n h g ((a:ℝ)/D) =
      (nodeNumerator n h g D a : ℝ) / ((n:ℝ)*g*(D:ℝ)^(n-1)) := by
  rw [thresholdCost_bernstein n h g hn hg]
  let f (k : ℕ) := a^k * (D-a)^(n-1-k) * rankTotal n h g k
  have hsum : (∑ k : Fin (n-1+1), f k.val) = nodeNumerator n h g D a :=
    Fin.sum_univ_eq_sum_range f _
  rw [← hsum, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro k _
  rw [BernQuad.binomialLaw_rational (n-1) D a hD ha k]
  have hp : ((n-1).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k.val ≤ n-1 by have := k.isLt; omega)).ne'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hg' : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold coefficient BernQuad.countNumerator f
  push_cast
  field_simp

/-- Actual low-set enumerator is directly executable on both orders, with strict signs, using the same all-parameter kernel theorem. -/
theorem four_keys_both_orders :
    actualCost 4 3 2 < 4*psi 3 2 ∧ actualCost 4 2 3 < 4*psi 2 3 := by
  constructor
  · apply (actual_lt_iff_naturals 4 3 2 (by decide) (by decide) (by decide)).2
    decide
  · apply (actual_lt_iff_naturals 4 2 3 (by decide) (by decide) (by decide)).2
    decide

end Shellsort.JK.Certified
end
