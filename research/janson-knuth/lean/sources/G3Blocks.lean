import Mathlib

/-!
The finite independent-source comparisons used in the all-threshold three-phase proof.
The four-source scalar and its physical expansion are described in g3-four-interface.md.
-/

namespace Shellsort.JK.G3

def pair (x y f₀ f₁ f₂ : ℝ) : ℝ :=
  (1-x)*(1-y)*f₀ + (x*(1-y)+(1-x)*y)*f₁ + x*y*f₂

def triple (x y z f₀ f₁ f₂ f₃ : ℝ) : ℝ :=
  (1-z)*pair x y f₀ f₁ f₂ + z*pair x y f₁ f₂ f₃

private theorem three_amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ ((x+y+z)/3)^3 := by
  have pos : 0 ≤ 4*(x+y+z)/3-z := by linarith
  nlinarith [mul_nonneg hz (sq_nonneg (x-y)),
    mul_nonneg pos (sq_nonneg (z-(x+y+z)/3))]

theorem centered_triple {x y z : ℝ} (sum : x+y+z=1) (f₀ f₁ f₂ f₃ : ℝ) :
    triple x y z f₀ f₁ f₂ f₃ = f₁ +
      (1-x)*(1-y)*(1-z)*(f₀-2*f₁+f₂) + x*y*z*(f₁-2*f₂+f₃) := by
  have cz : z=1-x-y := by linarith
  rw [cz]
  unfold triple pair
  ring

theorem complete_block_le {x y z : ℝ} (sx : x ∈ Set.Icc 0 1)
    (sy : y ∈ Set.Icc 0 1) (sz : z ∈ Set.Icc 0 1) (sum : x+y+z=1)
    {f₀ f₁ f₂ f₃ : ℝ} (conv₀ : 0 ≤ f₀-2*f₁+f₂) (conv₁ : 0 ≤ f₁-2*f₂+f₃) :
    triple x y z f₀ f₁ f₂ f₃ ≤ triple (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ := by
  have p₃ := three_amgm sx.1 sy.1 sz.1
  rw [sum] at p₃
  have p₀ := three_amgm (sub_nonneg.mpr sx.2) (sub_nonneg.mpr sy.2) (sub_nonneg.mpr sz.2)
  rw [show (1-x)+(1-y)+(1-z)=2 by linarith] at p₀
  rw [centered_triple sum, centered_triple (by norm_num : (1/3:ℝ)+1/3+1/3=1)]
  nlinarith [mul_le_mul_of_nonneg_right p₀ conv₀, mul_le_mul_of_nonneg_right p₃ conv₁]

theorem mixed_pair_increment (x y t f₀ f₁ f₂ : ℝ) :
    pair ((1-t)*x+t*y) (t*x+(1-t)*y) f₀ f₁ f₂ - pair x y f₀ f₁ f₂ =
      t*(1-t)*(x-y)^2*(f₀-2*f₁+f₂) := by unfold pair; ring

theorem rotated_pair_increment {x y z : ℝ} (sum : x+y+z=1) (f₀ f₁ f₂ : ℝ) :
    pair (1/3) (1/3) f₀ f₁ f₂ -
      (pair x y f₀ f₁ f₂ + pair y z f₀ f₁ f₂ + pair z x f₀ f₁ f₂)/3 =
      ((x-y)^2+(y-z)^2+(z-x)^2)/18*(f₀-2*f₁+f₂) := by
  have cz : z=1-x-y := by linarith
  rw [cz]
  unfold pair
  ring

theorem complete_pivot_strict {L : ℕ} (hL : 1 ≤ L) {A ω : ℂ}
    (root : ‖1+ω‖ ≤ 1) (lower : 0 < ‖A‖) (upper : ‖A‖ ≤ 1)
    {a b : ℝ} (slope : 0 < 3*a+b) (atom : 0 ≤ b) :
    0 < (3*a+b)/18*(‖A‖^2)^(L-1) +
      b/9*((‖A‖^2)^L - ((1+ω)*A^(3*L-1)).re) := by
  have bound : ((1+ω)*A^(3*L-1)).re ≤ (‖A‖^2)^L := calc
    _ ≤ ‖(1+ω)*A^(3*L-1)‖ := Complex.re_le_norm _
    _ = ‖1+ω‖ * ‖A‖^(3*L-1) := by rw [norm_mul, norm_pow]
    _ ≤ 1 * ‖A‖^(3*L-1) := mul_le_mul_of_nonneg_right root (by positivity)
    _ = ‖A‖^(3*L-1) := one_mul _
    _ ≤ ‖A‖^(2*L) := pow_le_pow_of_le_one (norm_nonneg _) upper (by omega)
    _ = (‖A‖^2)^L := pow_mul _ _ _
  have initial : 0 < (3*a+b)/18*(‖A‖^2)^(L-1) := by positivity
  exact add_pos_of_pos_of_nonneg initial (mul_nonneg (by positivity) (sub_nonneg.mpr bound))

end Shellsort.JK.G3

#print axioms Shellsort.JK.G3.complete_block_le
#print axioms Shellsort.JK.G3.complete_pivot_strict
