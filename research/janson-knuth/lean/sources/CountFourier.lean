import JKSign.Smoothing
import Mathlib.Analysis.Fourier.ZMod

/-! Product Fourier coefficients of a payoff depending on a sum of arc hits. -/
noncomputable section
namespace Shellsort.JK.Mode
open Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g]

/-- One factor of the normalized negative-exponent Fourier coefficient. -/
def weight (k x : ZMod g) : ℂ := (g : ℂ)⁻¹ * stdAddChar (-(x*k))

theorem weight_sum (k : ZMod g) : ∑ x, weight k x = if k=0 then 1 else 0 := by
  by_cases hk : k=0
  · subst k
    simp [weight, ZMod.card, NeZero.ne (g : ℂ)]
  · have raw : ∑ x : ZMod g, stdAddChar ((-k)*x) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar g (neg_ne_zero.mpr hk))
    simp only [weight, ← mul_sum, ite_eq_right hk, show ∀ x : ZMod g, -(x*k) = (-k)*x from fun _ => by ring, raw, mul_zero]

/-- Fourier coefficient of the hit indicator, including its mass at frequency zero. -/
def hitMode (H : ZMod g → Bool) (k : ZMod g) : ℂ :=
  ∑ x, if H x then weight k x else 0

/-- Haar-normalized product Fourier coefficient on n independent phase coordinates. -/
def productCoeff {n : ℕ} (k : Fin n → ZMod g) (F : (Fin n → ZMod g) → ℂ) : ℂ :=
  ∑ x, (∏ i, weight (k i) (x i)) * F x

def hitCount {n : ℕ} (H : ZMod g → Bool) (x : Fin n → ZMod g) : ℕ := bitCount (fun i => H (x i))

def activeCount {n : ℕ} (k : Fin n → ZMod g) : ℕ := ∑ i, if k i=0 then 0 else 1

/-- Forward difference of an arbitrary count payoff. -/
def difference (f : ℕ → ℂ) (m : ℕ) : ℂ := f (m+1)-f m

/-- Apply one Bernoulli trial to a complex payoff. -/
def countTrial (p : ℂ) (f : ℕ → ℂ) (m : ℕ) : ℂ := f m + p * difference f m

theorem difference_commutes_trial (p : ℂ) : Function.Commute difference (countTrial p) := by
  intro f
  funext m
  simp only [difference, countTrial]
  ring

omit [NeZero g] in
private theorem activeCount_le {n : ℕ} (k : Fin n → ZMod g) : activeCount k ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := sum_le_sum (fun _ _ => by split <;> decide)
    _ = _ := by simp

private theorem one_mode (H : ZMod g → Bool) (k : ZMod g) (f : ℕ → ℂ) (m : ℕ) :
    (∑ x, weight k x * f ((if H x then 1 else 0)+m)) =
      (if k=0 then 1 else 0) * f m + hitMode H k * difference f m := by
  rw [← weight_sum k]
  simp only [hitMode, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases H x <;> simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, zero_mul,
    add_zero, Nat.one_add, difference]
  ring

omit [NeZero g] in
private theorem hitCount_cons {n : ℕ} (H : ZMod g → Bool) (a : ZMod g) (xs : Fin n → ZMod g) :
    hitCount H (Fin.cons a xs) = (if H a then 1 else 0) + hitCount H xs := by
  unfold hitCount bitCount
  rw [Fin.sum_univ_succ]
  rfl

private theorem first_coordinate {n : ℕ} (k : Fin (n+1) → ZMod g) (H : ZMod g → Bool)
    (f : ℕ → ℂ) :
    productCoeff k (fun x => f (hitCount H x)) =
      productCoeff (fun i => k i.succ) (fun x =>
        (if k 0=0 then 1 else 0)*f (hitCount H x) + hitMode H (k 0)*difference f (hitCount H x)) := by
  unfold productCoeff
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ZMod g)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, hitCount_cons]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← one_mode H (k 0) f (hitCount H x), mul_sum]
  apply sum_congr rfl
  intro a _
  ring

private theorem productCoeff_mul {n : ℕ} (k : Fin n → ZMod g) (F : (Fin n → ZMod g) → ℂ)
    (a : ℂ) : productCoeff k (fun x => a*F x) = a*productCoeff k F := by
  simp only [productCoeff, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/-- Exactly d nonzero frequencies force the d-th forward difference. Every
zero frequency averages one independent Bernoulli indicator with parameter
the uniform hit mass. The remaining factors are the individual indicator modes. -/
theorem count_product_fourier {n : ℕ} (k : Fin n → ZMod g) (H : ZMod g → Bool) (f : ℕ → ℂ) :
    productCoeff k (fun x => f (hitCount H x)) =
      (∏ i, if k i=0 then 1 else hitMode H (k i)) *
        (((countTrial (hitMode H 0))^[n-activeCount k]) ((difference^[activeCount k]) f)) 0 := by
  induction n generalizing f with
  | zero => simp [productCoeff, hitCount, bitCount, activeCount]
  | succ n ih =>
    let v (i : Fin n) := k i.succ
    have hd := activeCount_le v
    have hcount : activeCount k = (if k 0=0 then 0 else 1) + activeCount v := by
      simp only [activeCount, v, Fin.sum_univ_succ]
    rw [first_coordinate, Fin.prod_univ_succ, hcount]
    by_cases hk : k 0=0
    · simp only [hk, ite_true, one_mul, zero_add]
      change productCoeff v (fun x => countTrial (hitMode H 0) f (hitCount H x)) = _
      rw [ih v, show n+1-activeCount v = (n-activeCount v)+1 by omega, Function.iterate_succ_apply]
      rw [((difference_commutes_trial (hitMode H 0)).iterate_left (activeCount v)) f]
    · simp only [hk, ite_false, zero_mul, zero_add, Nat.one_add, Nat.succ_sub_succ_eq_sub]
      change productCoeff v (fun x => hitMode H (k 0) * difference f (hitCount H x)) = _
      rw [productCoeff_mul v (fun x => difference f (hitCount H x)), ih v,
        Function.iterate_succ_apply]
      ring

/-- Iterating the zero-frequency trial operator is exactly the expectation in
the P01 real-valued Bernoulli product law with a common probability. -/
theorem countTrial_iterate_real (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ((countTrial (p : ℂ))^[m]) (fun j => (f j : ℂ)) 0 =
      (trialExpectation (List.replicate m p) f : ℂ) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ]
    have hs : countTrial (p : ℂ) (fun j => (f j : ℂ)) =
        fun j => (trialStep p f j : ℂ) := by
      funext j
      simp only [countTrial, difference, trialStep, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hs, ih]
    rfl

end Shellsort.JK.Mode
end

