import FiniteVariation
import Shellsort.F09SecondBinomial

/-! Finite quadrature of Bernstein polynomials using the highest-degree count law. -/
noncomputable section
namespace BernQuad
open scoped BigOperators
open Shellsort Shellsort.F09Second MeasureTheory

def binomialLaw (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℝ := countMass n i.val t

def uniformLaw (n : ℕ) (_i : Fin (n+1)) : ℝ := (n+1 : ℝ)⁻¹

def quadLaw {ν : Type*} [Fintype ν] (n : ℕ) (w node : ν → ℝ)
    (i : Fin (n+1)) : ℝ := ∑ v, w v * binomialLaw n (node v) i

private theorem countMass_range_sum (n : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (n+1), countMass n i t = 1 := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), t^i * (1-t)^(n-i) * n.choose i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold countMass
      ring
    _ = _ := by rw [← add_pow, show t + (1-t) = 1 by ring, one_pow]

theorem binomialLaw_total (n : ℕ) (t : ℝ) : ∑ i, binomialLaw n t i = 1 := by
  exact (Fin.sum_univ_eq_sum_range (fun i => countMass n i t) (n+1)).trans
    (countMass_range_sum n t)

theorem uniformLaw_total (n : ℕ) : ∑ i, uniformLaw n i = 1 := by
  simp [uniformLaw, nsmul_eq_mul, show (n+1 : ℝ) ≠ 0 by positivity]

theorem quadLaw_total {ν : Type*} [Fintype ν] (n : ℕ) (w node : ν → ℝ) :
    ∑ i, quadLaw n w node i = ∑ v, w v := by
  unfold quadLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, binomialLaw_total, mul_one]

private theorem binomial_joint (N d : ℕ) (hd : d ≤ N) (t : ℝ)
    (s : Fin (N+1)) (j : Fin (d+1)) :
    binomialLaw N t s * hypergeom N d s j =
      if j.val ≤ s.val then
        countMass d j.val t * countMass (N-d) (s.val-j.val) t else 0 := by
  have hs : s.val ≤ N := by have := s.isLt; omega
  have hj : j.val ≤ d := by have := j.isLt; omega
  have hz : (N.choose s.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  by_cases hjs : j.val ≤ s.val
  · simp only [hypergeom, ite_eq_left hjs, binomialLaw, countMass]
    by_cases hrest : s.val-j.val ≤ N-d
    · have hp : t^s.val = t^j.val * t^(s.val-j.val) := by
        rw [← pow_add, show j.val+(s.val-j.val)=s.val by omega]
      have hq : (1-t)^(N-s.val) = (1-t)^(d-j.val) * (1-t)^(N-d-(s.val-j.val)) := by
        rw [← pow_add, show (d-j.val)+(N-d-(s.val-j.val))=N-s.val by omega]
      rw [hp, hq]
      field_simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : N-d < s.val-j.val)]
  · simp [hypergeom, hjs]

private theorem sum_shifted (N d j : ℕ) (hd : d ≤ N) (hj : j ≤ d)
    (f : ℕ → ℝ) (hf : ∀ k, N-d < k → f k = 0) :
    (∑ s ∈ Finset.range (N+1), if j ≤ s then f (s-j) else 0) =
      ∑ k ∈ Finset.range (N-d+1), f k := by
  rw [show N+1 = j+(N+1-j) by omega, Finset.sum_range_add]
  have prefix_zero : (∑ s ∈ Finset.range j, if j ≤ s then f (s-j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact ite_eq_right (by have := Finset.mem_range.mp hs; omega)
  rw [prefix_zero, zero_add]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : N-d+1 ≤ N+1-j))
  intro k _ hk
  apply hf
  simp only [Finset.mem_range] at hk
  omega

/-- The concrete hypergeometric conditional law sends every binomial count to its
lower-degree binomial count at the very same parameter. -/
theorem thin_binomial (N d : ℕ) (hd : d ≤ N) (t : ℝ) :
    push (hypergeom N d) (binomialLaw N t) = binomialLaw d t := by
  funext j
  let f (k : ℕ) := countMass d j.val t * countMass (N-d) k t
  let g (s : ℕ) := if j.val ≤ s then f (s-j.val) else 0
  calc
    _ = ∑ s : Fin (N+1), g s.val :=
      Finset.sum_congr rfl fun s _ => binomial_joint N d hd t s j
    _ = ∑ s ∈ Finset.range (N+1), g s := Fin.sum_univ_eq_sum_range g _
    _ = ∑ k ∈ Finset.range (N-d+1), f k :=
      sum_shifted N d j.val hd (by have := j.isLt; omega) f
        (fun k hk => by simp [f, countMass, Nat.choose_eq_zero_of_lt hk])
    _ = _ := by
      dsimp [f]
      rw [← Finset.mul_sum, countMass_range_sum, mul_one]
      rfl

/-- A unit-interval uniform mixing parameter gives a uniform count. -/
theorem integral_binomialLaw (n : ℕ) (i : Fin (n+1)) :
    ∫ t : ℝ in 0..1, binomialLaw n t i = uniformLaw n i := by
  have hi : i.val ≤ n := by have := i.isLt; omega
  have fact : (n.choose i.val : ℝ) * i.val.factorial * (n-i.val).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hz : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  simp only [binomialLaw, countMass, mul_assoc]
  rw [intervalIntegral.integral_const_mul, integer_beta_integral,
    show i.val+(n-i.val)+1 = n+1 by omega, Nat.factorial_succ]
  simp only [uniformLaw, Nat.cast_mul, Nat.cast_add_one]
  field_simp
  linarith

/-- Degree reduction acts on the uniform mixture by the same kernel as for each node. -/
theorem thin_uniform (N d : ℕ) (hd : d ≤ N) :
    push (hypergeom N d) (uniformLaw N) = uniformLaw d := by
  funext j
  calc
    _ = ∫ t : ℝ in 0..1, push (hypergeom N d) (binomialLaw N t) j := by
      unfold push
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro s _
        rw [intervalIntegral.integral_mul_const, integral_binomialLaw]
      · intro s _
        apply Continuous.intervalIntegrable
        unfold binomialLaw countMass
        fun_prop
    _ = _ := by simp_rw [thin_binomial N d hd, integral_binomialLaw]

theorem thin_quad {ν : Type*} [Fintype ν] (N d : ℕ) (hd : d ≤ N) (w node : ν → ℝ) :
    push (hypergeom N d) (quadLaw N w node) = quadLaw d w node := by
  funext j
  unfold push quadLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun z : ℝ => w v * z) (congrFun (thin_binomial N d hd (node v)) j)

theorem integral_bernstein_cost (n : ℕ) (f : Fin (n+1) → ℝ) :
    (∫ t : ℝ in 0..1, mean (binomialLaw n t) f) = mean (uniformLaw n) f := by
  unfold mean
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_mul_const, integral_binomialLaw]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold binomialLaw countMass
    fun_prop

theorem quad_bernstein_cost {ν : Type*} [Fintype ν] (n : ℕ)
    (w node : ν → ℝ) (f : Fin (n+1) → ℝ) :
    (∑ v, w v * mean (binomialLaw n (node v)) f) = mean (quadLaw n w node) f := by
  unfold mean quadLaw
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Every lower-degree Bernstein polynomial with coefficients in [0,L] pays the same
highest-degree error. The finite weights may even be signed if they sum to one. -/
theorem highest_degree_quadrature_error {ν : Type*} [Fintype ν] (N d : ℕ) (hd : d ≤ N)
    (w node : ν → ℝ) (hw : ∑ v, w v = 1) (f : Fin (d+1) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf0 : ∀ i, 0 ≤ f i) (hfL : ∀ i, f i ≤ L) :
    |(∫ t : ℝ in 0..1, mean (binomialLaw d t) f) -
      (∑ v, w v * mean (binomialLaw d (node v)) f)| ≤
      L * excess (quadLaw N w node) (uniformLaw N) := by
  rw [integral_bernstein_cost, quad_bernstein_cost, abs_sub_comm]
  have hm : ∑ i, quadLaw d w node i = ∑ i, uniformLaw d i := by
    rw [quadLaw_total, uniformLaw_total, hw]
  apply (abs_mean_sub_le_excess _ _ _ _ hm hf0 hfL).trans
  apply mul_le_mul_of_nonneg_left _ hL
  simpa only [thin_quad N d hd, thin_uniform N d hd] using
    excess_thinning_le N d hd (quadLaw N w node) (uniformLaw N)

/-- The maxima over remainders, with remainder-specific degrees and coefficients, satisfy
the same error bound, including when the maximizing remainders are different. -/
theorem highest_degree_argmax {ν ρ : Type*} [Fintype ν] (N : ℕ)
    (rs : Finset ρ) (hne : rs.Nonempty) (d : ρ → ℕ) (hd : ∀ r ∈ rs, d r ≤ N)
    (w node : ν → ℝ) (hw : ∑ v, w v = 1) (f : (r : ρ) → Fin (d r+1) → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hf0 : ∀ r ∈ rs, ∀ i, 0 ≤ f r i)
    (hfL : ∀ r ∈ rs, ∀ i, f r i ≤ L) :
    let A (r : ρ) := ∫ t : ℝ in 0..1, mean (binomialLaw (d r) t) (f r)
    let B (r : ρ) := ∑ v, w v * mean (binomialLaw (d r) (node v)) (f r)
    ∃ a ∈ rs, ∃ b ∈ rs, (∀ r ∈ rs, A r ≤ A a) ∧ (∀ r ∈ rs, B r ≤ B b) ∧
      |A a - B b| ≤ L * excess (quadLaw N w node) (uniformLaw N) := by
  apply finite_argmax_error rs hne
  intro r hr
  exact highest_degree_quadrature_error N (d r) (hd r hr) w node hw (f r) L hL (hf0 r hr) (hfL r hr)

/-- Converting an upper estimate from the finite program into simultaneous strict integral
bounds. The Bernstein representation, coefficient cap, and pointwise quadrature-cost upper
estimates are explicit input hypotheses. -/
theorem finite_physical_certificate {ν ρ : Type*} [Fintype ν] (N : ℕ)
    (rs : Finset ρ) (d : ρ → ℕ) (hd : ∀ r ∈ rs, d r ≤ N)
    (w node : ν → ℝ) (hw : ∑ v, w v = 1) (hnode : ∀ v, node v ∈ Set.Icc (0:ℝ) 1)
    (F : ρ → ℝ → ℝ) (f : (r : ρ) → Fin (d r+1) → ℝ)
    (hrepr : ∀ r ∈ rs, ∀ t ∈ Set.Icc (0:ℝ) 1, F r t = mean (binomialLaw (d r) t) (f r))
    (L : ℝ) (hL : 0 ≤ L) (hf0 : ∀ r ∈ rs, ∀ i, 0 ≤ f r i)
    (hfL : ∀ r ∈ rs, ∀ i, f r i ≤ L) (upper : ρ → ℝ) (winner : ρ) (target : ℝ)
    (hupper : ∀ r ∈ rs, ∑ v, w v * F r (node v) ≤ upper r)
    (hwin : winner ∈ rs ∧ ∀ r ∈ rs, upper r ≤ upper winner)
    (hgap : upper winner + L * excess (quadLaw N w node) (uniformLaw N) < target) :
    ∀ r ∈ rs, (∫ t : ℝ in 0..1, F r t) < target := by
  intro r hr
  have hint : (∫ t : ℝ in 0..1, F r t) =
      ∫ t : ℝ in 0..1, mean (binomialLaw (d r) t) (f r) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hrepr r hr t (by simpa only [Set.uIcc_of_le zero_le_one] using ht)
  have hnodes : (∑ v, w v * F r (node v)) =
      ∑ v, w v * mean (binomialLaw (d r) (node v)) (f r) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [hrepr r hr (node v) (hnode v)]
  have he := (abs_le.mp (highest_degree_quadrature_error N (d r) (hd r hr)
    w node hw (f r) L hL (hf0 r hr) (hfL r hr))).2
  rw [hint]
  linarith [hupper r hr, hwin.2 r hr]

theorem remainder_degree_le (h b r : ℕ) (hr : r < h) :
    h*(b+1)+r-1 ≤ h*(b+1)+h-2 := by omega


end BernQuad
