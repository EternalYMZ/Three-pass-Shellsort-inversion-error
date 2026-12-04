import G3Remainders

noncomputable section
namespace Shellsort.JK.G3

def four (x y z w f₀ f₁ f₂ f₃ f₄ : ℝ) :=
  pair z w (pair x y f₀ f₁ f₂) (pair x y f₁ f₂ f₃) (pair x y f₂ f₃ f₄)

def fairLast (w f₀ f₁ f₂ f₃ f₄ : ℝ) :=
  (1-w)*triple (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ +
    w*triple (1/3) (1/3) (1/3) f₁ f₂ f₃ f₄

private theorem four_split (x y z w f₀ f₁ f₂ f₃ f₄ : ℝ) :
    four x y z w f₀ f₁ f₂ f₃ f₄ =
     (1-w)*triple x y z f₀ f₁ f₂ f₃ + w*triple x y z f₁ f₂ f₃ f₄ := by
  unfold four triple pair
  ring

private theorem convex_pair {x y : ℝ} (hₓ : x∈Set.Icc (0:ℝ) 1) (hᵧ : y∈Set.Icc (0:ℝ) 1)
    {f₀ f₁ f₂ f₃ f₄ : ℝ} (c₀ : 0≤f₀-2*f₁+f₂) (c₁ : 0≤f₁-2*f₂+f₃) (c₂ : 0≤f₂-2*f₃+f₄) :
    0 ≤ pair x y f₀ f₁ f₂ - 2*pair x y f₁ f₂ f₃ + pair x y f₂ f₃ f₄ := by
  have form : pair x y f₀ f₁ f₂ - 2*pair x y f₁ f₂ f₃ + pair x y f₂ f₃ f₄ =
      pair x y (f₀-2*f₁+f₂) (f₁-2*f₂+f₃) (f₂-2*f₃+f₄) := by unfold pair; ring
  rw [form]
  unfold pair
  have nx := sub_nonneg.mpr hₓ.2
  have ny := sub_nonneg.mpr hᵧ.2
  have px := hₓ.1
  have py := hᵧ.1
  positivity

def mix (t x y : ℝ) := (1-t)*x+t*y

private theorem mix_unit {t x y : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) : mix t x y∈Set.Icc (0:ℝ) 1 := by
  unfold mix
  have nt := sub_nonneg.mpr ht.2
  constructor
  · exact add_nonneg (mul_nonneg nt hx.1) (mul_nonneg ht.1 hy.1)
  · linarith [mul_le_mul_of_nonneg_left hx.2 nt,mul_le_mul_of_nonneg_left hy.2 ht.1]

private theorem four_target {t a b c : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (sum : a+b+c=1) {f₀ f₁ f₂ f₃ f₄ : ℝ}
    (c₀ : 0≤f₀-2*f₁+f₂) (c₁ : 0≤f₁-2*f₂+f₃) (c₂ : 0≤f₂-2*f₃+f₄) :
    four (mix t a b) (mix t b c) c a f₀ f₁ f₂ f₃ f₄ ≤
       fairLast (mix t a c) f₀ f₁ f₂ f₃ f₄ := by
  let x := mix t a b
  let y := mix t b c
  have hx : x∈Set.Icc (0:ℝ) 1 := mix_unit ht ha hb
  have hy : y∈Set.Icc (0:ℝ) 1 := mix_unit ht hb hc
  have hz := mix_unit ht hc ha
  have hr := mix_unit ht ha hc
  have same : x+y+mix t c a=1 := by
    dsimp [x,y,mix]
    linear_combination sum
  have lift : four x y c a f₀ f₁ f₂ f₃ f₄ ≤ four x y (mix t c a) (mix t a c) f₀ f₁ f₂ f₃ f₄ := by
    apply sub_nonneg.mp
    unfold four
    rw [show mix t c a = (1-t)*c+t*a by rfl, show mix t a c=t*c+(1-t)*a by unfold mix; ring,
      mixed_pair_increment]
    exact mul_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _))
      (convex_pair hx hy c₀ c₁ c₂)
  refine lift.trans ?_
  rw [four_split]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (complete_block_le hx hy hz same c₀ c₁) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left (complete_block_le hx hy hz same c₁ c₂) hr.1)

/-- The four residual sources, when none is marked. The expectation averages
three rotations of a target independent of this block. -/
theorem external_four_le {t a b c : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (sum : a+b+c=1) {f₀ f₁ f₂ f₃ f₄ : ℝ}
    (c₀ : 0≤f₀-2*f₁+f₂) (c₁ : 0≤f₁-2*f₂+f₃) (c₂ : 0≤f₂-2*f₃+f₄) :
    (four (mix t a b) (mix t b c) c a f₀ f₁ f₂ f₃ f₄ +
     four (mix t b c) (mix t c a) a b f₀ f₁ f₂ f₃ f₄ +
     four (mix t c a) (mix t a b) b c f₀ f₁ f₂ f₃ f₄)/3 ≤
          four (1/3) (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ f₄ := by
  have a₁ := four_target ht ha hb hc sum c₀ c₁ c₂
  have a₂ := four_target ht hb hc ha (by linarith) c₀ c₁ c₂
  have a₃ := four_target ht hc ha hb (by linarith) c₀ c₁ c₂
  have identity : (fairLast (mix t a c) f₀ f₁ f₂ f₃ f₄ +
       fairLast (mix t b a) f₀ f₁ f₂ f₃ f₄+fairLast (mix t c b) f₀ f₁ f₂ f₃ f₄)/3 =
       four (1/3) (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ f₄ := by
    rw [four_split]
    unfold fairLast mix
    linear_combination (triple (1/3) (1/3) (1/3) f₁ f₂ f₃ f₄ -
      triple (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃)/3 * sum
  linarith

end Shellsort.JK.G3

namespace Shellsort.JK.ThreePhase
open Shellsort.JK.G3

def actualExternalFour (m : ℕ) (t f₀ f₁ f₂ f₃ f₄ : ℝ) :=
  (∑ j : Fin 3, four (residue t (m+1) 0 j) (residue t (m+1) 1 j)
      (residue t m 2 j) (residue t m 0 j) f₀ f₁ f₂ f₃ f₄)/3

theorem real_four_external_le (m : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    {f₀ f₁ f₂ f₃ f₄ : ℝ} (c₀ : 0≤f₀-2*f₁+f₂) (c₁ : 0≤f₁-2*f₂+f₃)
    (c₂ : 0≤f₂-2*f₃+f₄) :
    actualExternalFour m t f₀ f₁ f₂ f₃ f₄ ≤
      four (1/3) (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ f₄ := by
  have bound := external_four_le ht (residue_unit ht m 0 0) (residue_unit ht m 1 0)
    (residue_unit ht m 2 0) (residue_all_sources t m 0) c₀ c₁ c₂
  convert bound using 1
  unfold actualExternalFour
  simp only [Fin.sum_univ_three,residue,probability_closed]
  norm_num [color,rot,mix]
  ring

end Shellsort.JK.ThreePhase
end

#print axioms Shellsort.JK.G3.external_four_le
#print axioms Shellsort.JK.ThreePhase.real_four_external_le
