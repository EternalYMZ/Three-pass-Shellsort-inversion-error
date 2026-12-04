import CrossThresholdRate
import CrossFloor
import Shellsort.F09PhaseCrossCostLimit

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

/-- Finite shape-window conversion; put u = n^(1/4) in applications. -/
theorem shape_scale {g h u a b c : ℝ} (up : 0<u) (ap : 0<a) (cp : 0<c)
    (gl : a*u≤g) (gu : g≤b*u) (hl : c*u^2≤h) :
    1/g+g/h ≤ (1/a+b/c)/u := by
  have gp : 0<g := (mul_pos ap up).trans_le gl
  have hp : 0<h := (mul_pos cp (sq_pos_of_pos up)).trans_le hl
  have bp : 0<b := by by_contra! hb; linarith only [gu,gp,mul_nonpos_of_nonpos_of_nonneg hb up.le]
  have A := one_div_le_one_div_of_le (mul_pos ap up) gl
  have B := div_le_div₀ (mul_nonneg bp.le up.le) gu (mul_pos cp (sq_pos_of_pos up)) hl
  apply (add_le_add A B).trans_eq
  field_simp

theorem arc_error_window {h g : ℕ} (hg : 0<g) (hp : 0<h) :
    arcError g h ≤ ((2/π^2)*(9*π^2+1)+1)*(1/(g:ℝ)+(g:ℝ)/h) := by
  have G : (1:ℝ)≤g := by exact_mod_cast hg
  have H : (0:ℝ)<h := by exact_mod_cast hp
  let C := (2/π^2)*(9*π^2+1)
  have A : (3*(g:ℝ)+1)/(4*h)≤(g:ℝ)/h := by
    apply (div_le_div_iff₀ (by positivity) H).mpr
    nlinarith only [mul_le_mul_of_nonneg_right G H.le]
  have B : 0≤C*((g:ℝ)/h) := by dsimp [C]; positivity
  have D : 0≤1/(g:ℝ) := by positivity
  calc
    arcError g h = C*(1/(g:ℝ))+(3*(g:ℝ)+1)/(4*h) := by dsimp [arcError,C]; ring
    _ ≤ C*(1/(g:ℝ))+(g:ℝ)/h := add_le_add le_rfl A
    _ ≤ (C+1)*(1/(g:ℝ)+(g:ℝ)/h) := by nlinarith only [B,D]

/-- Both physical variance-error parameters are O(n^(-1/4)) with explicit
constants throughout a compact critical shape/heat-clock window. -/
theorem critical_variance_parameters {n h g m : ℕ} (np : 0<n) (hg : 0<g) (hp : 0<h)
    {a b c M : ℝ} (ap : 0<a) (cp : 0<c)
    (gl : a*sqrt (sqrt n)≤g) (gu : (g:ℝ)≤b*sqrt (sqrt n))
    (hl : c*sqrt n≤h) (clk : ((m+1:ℕ):ℝ)/(g:ℝ)^2≤M) :
    arcError g h ≤ (((2/π^2)*(9*π^2+1)+1)*(1/a+b/c))/sqrt (sqrt n) ∧
    referenceError g h m ≤ ((1+(9*π^2+1)/(2*π^2)+3*(1+2*M))*(1/a+b/c))/sqrt (sqrt n) := by
  have up : 0<sqrt (sqrt (n:ℝ)) := by positivity
  have shape := shape_scale up ap cp gl gu (by simpa only [sq_sqrt (sqrt_nonneg (n:ℝ))] using hl)
  have z : 0≤M := (by positivity : 0≤((m+1:ℕ):ℝ)/(g:ℝ)^2).trans clk
  constructor
  · apply (arc_error_window hg hp).trans
    exact (mul_le_mul_of_nonneg_left shape (by positivity)).trans_eq (by ring)
  · apply (reference_error_window hg hp clk).trans
    exact (mul_le_mul_of_nonneg_left shape (by positivity)).trans_eq (by ring)

/-- Actual second centered moment of a signed two-class product source,
including a deterministic carry in the comparison. -/
theorem pair_field_variance_error {h g m j k a b : ℕ} (hp : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (hj : j<g) (hk : k<g) (ha : a≤h) (hb : b≤h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (carry : ℝ) :
    |centeredSecond (productWeight (phasePairWeight (h:=h) m a b t))
      (fun z => carry + ∑ s : PhasePairSource h, phasePairVisit g j k m a b s (z s))/h -
      2*((m:ℝ)/g^2*v t+W ((m:ℝ)/g^2*v t))| ≤ 2*referenceError g h m := by
  have norm (s : PhasePairSource h) : ∑ x, phasePairWeight m a b t s x = 1 :=
    bernoulliVectorWeight_sum _ _
  rw [centeredSecond_add_const _ _ (productWeight_sum _ norm),productWeight_variance_sum _ _ norm,
    phasePair_variance]
  exact two_class_variance_error hp hg hc hj hk ha hb ht

end Shellsort.F09.Rate
end