import PhysicalCriterion
import SharpReward

/-! Actual, sharply bounded Bernstein quadrature for every coprime ordered pair of gaps. -/
noncomputable section
namespace Shellsort.JK.Certified
open scoped BigOperators
open Finset

def rawCap (h g : ℕ) : ℝ := (((h-1)*(g-1) : ℕ):ℝ)/2

theorem pivotReward_sharp {n : ℕ} (h g : ℕ) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g)
    (i : Fin n) (B : Finset (Fin n)) : (pivotReward h g i B : ℝ) ≤ rawCap h g := by
  have H : 2 * pivotReward h g i B ≤ (h-1)*(g-1) := Families.tagged_reward_cap hh hg hc i B
  have hr : 2*(pivotReward h g i B : ℝ) ≤ (((h-1)*(g-1) : ℕ):ℝ) := by exact_mod_cast H
  unfold rawCap
  linarith

/-- The actual coefficients, with both sharp bounds proved from the actual cyclic arcs. -/
theorem physical_coefficient_bounds {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : Nat.Coprime h g) (k : Fin (n-1+1)) :
    coefficient n h g k ∈ Set.Icc 0 ((((h-1)*(g-1):ℕ):ℝ)/(2*g)) := by
  have H := coefficient_le_of_pivot n h g hn hg (rawCap h g)
    (fun i B _ => pivotReward_sharp h g hh hg hc i B) k
  refine ⟨coefficient_nonneg _ _ _ _, ?_⟩
  simpa only [rawCap, div_div] using H

/-- The quadrature error applies to the executed final pass without any assumptions
about a representation, a coefficient cap, conservation of mass, or computed cost data. -/
theorem physical_sharp_quadrature {ν : Type*} [Fintype ν] (n h g N : ℕ)
    (hn : 0<n) (hh : 0<h) (hg : 0<g) (hc : Nat.Coprime h g) (hd : n-1 ≤ N)
    (w node : ν → ℝ) (hw : ∑ v, w v = 1) :
    |2*actualCost n h g/((n:ℝ)*g) - ∑ v, w v * thresholdCost n h g (node v)| ≤
      ((((h-1)*(g-1):ℕ):ℝ)/(2*g)) *
        BernQuad.excess (BernQuad.quadLaw N w node) (BernQuad.uniformLaw N) := by
  have hK : 0 ≤ rawCap h g := by unfold rawCap; positivity
  simpa only [rawCap, div_div] using actual_quadrature_error n h g N hn hh hg hc hd w node hw
    (rawCap h g) hK (fun i B _ => pivotReward_sharp h g hh hg hc i B)

variable {ν : Type*} [Fintype ν]

def quadratureNumerator (n h g D : ℕ) (w a : ν → ℕ) : ℕ :=
  ∑ v, w v * nodeNumerator n h g D (a v)

def quadratureDenominator (n g D : ℕ) (w : ν → ℕ) : ℕ := (∑ u, w u)*n*g*D^(n-1)

def variationNumerator (N D : ℕ) (w a : ν → ℕ) : ℕ :=
  ∑ i, ((N+1)*BernQuad.integerProfile N D w a i - (∑ v, w v)*D^N)

def variationDenominator (N D : ℕ) (w : ν → ℕ) : ℕ := ((∑ v, w v)*D^N)*(N+1)

theorem rational_node_sum (n h g D : ℕ) (hn : 0<n) (hg : 0<g)
    (w a : ν → ℕ) (hw : 0 < ∑ v, w v) (hD : 0<D) (ha : ∀ v, a v ≤ D) :
    (∑ v, ((w v:ℝ)/(∑ u, w u : ℕ)) * thresholdCost n h g ((a v:ℝ)/D)) =
      (quadratureNumerator n h g D w a : ℝ) / quadratureDenominator n g D w := by
  unfold quadratureNumerator quadratureDenominator
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro v _
  rw [thresholdCost_rational n h g D (a v) hn hg hD (ha v)]
  have hws : (∑ u, (w u:ℝ)) ≠ 0 := by exact_mod_cast hw.ne'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hg' : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

/-- Both fractions of this all-parameter absolute error bound use natural integer
arithmetic. The true mean is still the mean of the executed two sorts and final insertion. -/
theorem rational_physical_error (n h g N D : ℕ) (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : Nat.Coprime h g) (hd : n-1 ≤ N) (w a : ν → ℕ) (hw : 0 < ∑ v, w v)
    (hD : 0<D) (ha : ∀ v, a v ≤ D) :
    |2*actualCost n h g/((n:ℝ)*g) -
      (quadratureNumerator n h g D w a : ℝ)/quadratureDenominator n g D w| ≤
      ((((h-1)*(g-1):ℕ):ℝ)/(2*g)) *
      ((variationNumerator N D w a : ℝ)/variationDenominator N D w) := by
  have Hsum : (∑ v, (w v:ℝ)/(∑ u, w u:ℕ)) = 1 := by
    rw [← sum_div, ← Nat.cast_sum, div_self (by exact_mod_cast hw.ne')]
  have H := physical_sharp_quadrature n h g N hn hh hg hc hd
    (fun v => (w v:ℝ)/(∑ u, w u:ℕ)) (fun v => (a v:ℝ)/D) Hsum
  rw [rational_node_sum n h g D hn hg w a hw hD ha, BernQuad.rational_rule_distance N D w a hD ha hw] at H
  exact H

/-- Positive integer certificate with an exact node evaluator. Integer floor arithmetic in an
alternative evaluator can supply upper bounds separately. This theorem requires none. -/
theorem strict_of_rational_integer_test (n h g N D : ℕ) (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : Nat.Coprime h g) (hd : n-1 ≤ N) (w a : ν → ℕ) (hw : 0 < ∑ v, w v)
    (hD : 0<D) (ha : ∀ v, a v ≤ D)
    (check : (g*g^(h-1)) *
      (2*g*quadratureNumerator n h g D w a * variationDenominator N D w +
        ((h-1)*(g-1))*variationNumerator N D w a * quadratureDenominator n g D w) <
      2*g*referenceNumerator h g*quadratureDenominator n g D w*variationDenominator N D w) :
    actualCost n h g < n * psi h g := by
  let A : ℝ := quadratureDenominator n g D w
  let B : ℝ := variationDenominator N D w
  let C : ℝ := quadratureNumerator n h g D w a
  let V : ℝ := variationNumerator N D w a
  let T : ℝ := (((h-1)*(g-1):ℕ):ℝ)
  let R : ℝ := referenceNumerator h g
  have hA : 0 < A := by
    change 0 < (quadratureDenominator n g D w : ℝ)
    exact_mod_cast (show 0 < quadratureDenominator n g D w by unfold quadratureDenominator; positivity)
  have hB : 0 < B := by
    change 0 < (variationDenominator N D w : ℝ)
    exact_mod_cast (show 0 < variationDenominator N D w by unfold variationDenominator; positivity)
  have gpos : (0:ℝ)<g := by exact_mod_cast hg
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have cr : ((g:ℝ)*(g:ℝ)^(h-1)) * (2*g*C*B + T*V*A) < 2*g*R*A*B := by
    dsimp only [C, B, T, V, A, R]
    exact_mod_cast check
  have arb : C/A + T/(2*g)*(V/B) = (2*g*C*B+T*V*A)/(2*g*A*B) := by
    field_simp
  have comp : C/A + T/(2*g)*(V/B) < R/((g:ℝ)*(g:ℝ)^(h-1)) := by
    rw [arb, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [cr]
  have er : 2*actualCost n h g/((n:ℝ)*g) - C/A ≤ T/(2*g)*(V/B) :=
    (abs_le.mp (rational_physical_error n h g N D hn hh hg hc hd w a hw hD ha)).2
  have targetEq : 2*((n:ℝ)*psi h g)/((n:ℝ)*g) = R/((g:ℝ)*(g:ℝ)^(h-1)) := by
    rw [show 2*((n:ℝ)*psi h g) = n*(2*psi h g) by ring, psi_integer h g hg]
    dsimp only [R]
    field_simp
  rw [← targetEq] at comp
  have total : 2*actualCost n h g/((n:ℝ)*g) < 2*(n*psi h g)/((n:ℝ)*g) := by linarith
  have := (div_lt_div_iff_of_pos_right (show 0 < (n:ℝ)*g by positivity)).mp total
  linarith

end Shellsort.JK.Certified
end
