import BernsteinLaw

/-! Integer profiles underlying the rational quadrature distance in the finite checker. -/
noncomputable section
namespace BernQuad
open scoped BigOperators
open Shellsort.F09Second

def countNumerator (n D a i : ℕ) : ℕ := n.choose i * a^i * (D-a)^(n-i)

theorem countNumerator_zero (n D a : ℕ) : countNumerator n D a 0 = (D-a)^n := by
  simp [countNumerator]

/-- Integer division in the successive numerator calculation is exact at interior nodes. -/
theorem countNumerator_next (n D a i : ℕ) (hi : i < n) (ha : a < D) :
    countNumerator n D a i * (n-i) * a / ((i+1)*(D-a)) = countNumerator n D a (i+1) := by
  have hpow : (D-a)^(n-i) = (D-a)^(n-(i+1)) * (D-a) := by
    rw [← pow_succ, show n-(i+1)+1 = n-i by omega]
  have hm : countNumerator n D a i * (n-i)*a =
      countNumerator n D a (i+1)*((i+1)*(D-a)) := by
    unfold countNumerator
    calc
      _ = (n.choose i * (n-i)) * a^(i+1) * (D-a)^(n-(i+1)) * (D-a) := by
        rw [hpow, pow_succ a i]
        ring
      _ = _ := by rw [← Nat.choose_succ_right_eq n i]; ring
  rw [hm]
  exact Nat.mul_div_left _ (Nat.mul_pos (by omega) (by omega))

theorem binomialLaw_rational (n D a : ℕ) (hD : 0 < D) (ha : a ≤ D) (i : Fin (n+1)) :
    binomialLaw n ((a : ℝ)/D) i = (countNumerator n D a i : ℝ)/(D:ℝ)^n := by
  have hne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hcomp : 1-(a : ℝ)/D = ((D-a : ℕ):ℝ)/D := by
    rw [Nat.cast_sub ha]
    field_simp
  have hpow : (D:ℝ)^n = (D:ℝ)^i.val * (D:ℝ)^(n-i.val) := by
    rw [← pow_add, show i.val+(n-i.val)=n by have := i.isLt; omega]
  unfold binomialLaw countMass countNumerator
  rw [hcomp, div_pow, div_pow, hpow]
  push_cast
  field_simp

def integerProfile {ν : Type*} [Fintype ν] (n D : ℕ) (w a : ν → ℕ)
    (i : Fin (n+1)) : ℕ := ∑ v, w v * countNumerator n D (a v) i.val

theorem rational_quadLaw {ν : Type*} [Fintype ν] (n D : ℕ) (w a : ν → ℕ)
    (hD : 0 < D) (ha : ∀ v, a v ≤ D) (hw : 0 < ∑ v, w v) :
    quadLaw n (fun v => (w v:ℝ)/(∑ u, w u : ℕ)) (fun v => (a v:ℝ)/D) =
      fun i => (integerProfile n D w a i : ℝ) / (((∑ v, w v) * D^n : ℕ):ℝ) := by
  funext i
  unfold quadLaw integerProfile
  calc
    _ = ∑ v, ((w v * countNumerator n D (a v) i.val : ℕ):ℝ) /
        (((∑ v, w v) * D^n : ℕ):ℝ) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [binomialLaw_rational n D (a v) hD (ha v) i]
      push_cast
      have hsum : (∑ u, (w u : ℝ)) ≠ 0 := by exact_mod_cast hw.ne'
      have hden : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
    _ = _ := by rw [← Finset.sum_div]; push_cast; rfl

/-- The natural subtraction in the numerator is precisely the positive part. -/
theorem excess_integer_profile (n Z : ℕ) (u : Fin (n+1) → ℕ) (hZ : 0 < Z) :
    excess (fun i => (u i:ℝ)/Z) (uniformLaw n) =
      ((∑ i, ((n+1)*u i-Z) : ℕ):ℝ) / ((Z*(n+1) : ℕ):ℝ) := by
  have hzn : (Z : ℝ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hn : (n+1 : ℝ) ≠ 0 := by positivity
  have hden : 0 ≤ (Z:ℝ)*(n+1) := by positivity
  unfold excess uniformLaw
  calc
    _ = ∑ i, ((((n+1)*u i-Z) : ℕ):ℝ) / ((Z:ℝ)*(n+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      have heq : (u i:ℝ)/Z - (n+1:ℝ)⁻¹ =
          ((n+1:ℝ)*u i-Z)/((Z:ℝ)*(n+1)) := by field_simp
      rw [heq]
      by_cases h : Z ≤ (n+1)*u i
      · have h' : (Z:ℝ) ≤ (n+1:ℝ)*u i := by exact_mod_cast h
        rw [max_eq_left (div_nonneg (sub_nonneg.mpr h') hden), Nat.cast_sub h]
        push_cast
        rfl
      · have hn' : (n+1)*u i ≤ Z := by omega
        have h' : (n+1:ℝ)*u i ≤ Z := by exact_mod_cast hn'
        rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hden),
          Nat.sub_eq_zero_of_le hn']
        simp
    _ = _ := by rw [← Finset.sum_div]; push_cast; rfl

/-- Closed form of the integer fraction returned by the quadrature distance algorithm. -/
theorem rational_rule_distance {ν : Type*} [Fintype ν] (n D : ℕ) (w a : ν → ℕ)
    (hD : 0 < D) (ha : ∀ v, a v ≤ D) (hw : 0 < ∑ v, w v) :
    let Z := (∑ v, w v) * D^n
    excess (quadLaw n (fun v => (w v:ℝ)/(∑ u, w u : ℕ)) (fun v => (a v:ℝ)/D))
        (uniformLaw n) =
      ((∑ i, ((n+1)*integerProfile n D w a i-Z) : ℕ):ℝ) / ((Z*(n+1) : ℕ):ℝ) := by
  dsimp only
  rw [rational_quadLaw n D w a hD ha hw]
  exact excess_integer_profile n _ _ (Nat.mul_pos hw (Nat.pow_pos hD))

end BernQuad
