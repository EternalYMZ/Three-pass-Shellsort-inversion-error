import Mathlib

/-! The two-source circular comparison uses squared averaged interval indicators. -/
noncomputable section
namespace Shellsort.JK.TwoFirst
open Finset
open scoped BigOperators

variable {G α : Type*} [Fintype G] [AddCommGroup G] [Fintype α]

def corr (f : G → ℝ) (z : G) : ℝ := ∑ x, f x * f (x+z)
def smooth (p : α → ℝ) (d : α → G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ u, p u*f (x+d u)

private theorem translate_sum (f : G → ℝ) (d : G) : ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem corr_neg (f : G → ℝ) (z : G) : corr f (-z) = corr f z := by
  unfold corr
  calc
    _ = ∑ x : G, (fun y => f y * f (y+z)) (x-z) := by
      apply sum_congr rfl
      intro x _
      simp [sub_eq_add_neg, mul_comm]
    _ = _ := by simpa only [sub_eq_add_neg] using
      translate_sum (fun y => f y * f (y+z)) (-z)

/-- Autocorrelation of a difference of independent, identically distributed
positions. This identity is valid for arbitrary signed weights as well. -/
theorem difference_corr (p : α → ℝ) (d : α → G) (f : G → ℝ) (z : G) :
    (∑ u, ∑ v, p u*p v*corr f (d v-d u+z)) = corr (smooth p d f) z := by
  have shifted (u v : α) : ∑ x, f (x+d u)*f (x+z+d v) = corr f (d v-d u+z) := by
    unfold corr
    calc
      _ = ∑ x : G, (fun y => f y * f (y+(d v-d u+z))) (x+d u) := by
        apply sum_congr rfl
        intro x _
        dsimp only
        rw [show x+d u+(d v-d u+z) = x+z+d v by abel]
      _ = _ := translate_sum (fun y => f y*f (y+(d v-d u+z))) (d u)
  let term := fun (x:G) (u v:α) => p u*f (x+d u)*(p v*f (x+z+d v))
  have expand : corr (smooth p d f) z = ∑ x, ∑ u, ∑ v, term x u v := by
    unfold corr smooth
    apply sum_congr rfl
    intro x _
    rw [sum_mul]
    simp_rw [mul_sum]
    rfl
  rw [expand, sum_comm (s:=univ) (t:=univ) (f:=fun x u => ∑ v, term x u v)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun x v => term x u v)]
  apply sum_congr rfl
  intro v _
  rw [← shifted, mul_sum]
  apply sum_congr rfl
  intro x _
  dsimp only [term]
  ring

theorem smooth_sum (p : α → ℝ) (d : α → G) (f : G → ℝ) (hp : ∑ u, p u = 1) :
    ∑ x, smooth p d f x = ∑ x, f x := by
  unfold smooth
  rw [sum_comm]
  simp_rw [← mul_sum, translate_sum, ← sum_mul, hp, one_mul]

def fairShift (f : G → ℝ) (z x : G) := (f x + f (x+z))/2

theorem fairShift_sum (f : G → ℝ) (z : G) : ∑ x, fairShift f z x = ∑ x, f x := by
  unfold fairShift
  rw [← sum_div, sum_add_distrib, translate_sum]
  ring

theorem fairShift_energy (f : G → ℝ) (z : G) :
    2*corr (fairShift f z) 0 = corr f 0 + corr f z := by
  have sq := translate_sum (fun x => (f x)^2) z
  have exp (x : G) : (f x+f (x+z))/2*((f x+f (x+z))/2) =
      ((f x)^2+2*(f x*f (x+z))+(f (x+z))^2)/4 := by ring
  unfold fairShift corr
  simp only [add_zero,exp, ← sum_div, sum_add_distrib, ← mul_sum]
  rw [sq]
  ring

theorem energy_lower (f : G → ℝ) : (∑ x, f x)^2 ≤ Fintype.card G*corr f 0 := by
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (s:=univ) (fun _ : G => (1:ℝ)) f
  simpa [corr, sq] using cauchy

/-- Both the ordinary difference of iid variables and the same difference with
an extra fair-bit difference have at least the uniform-reference overlap. -/
theorem both_energies (p : α → ℝ) (d : α → G) (f : G → ℝ) (z : G)
    (hp : ∑ u, p u = 1) :
    (∑ x, f x)^2 ≤ Fintype.card G * corr (smooth p d f) 0 ∧
    (∑ x, f x)^2 ≤ Fintype.card G *
      ((corr (smooth p d f) 0+corr (smooth p d f) z)/2) := by
  let s := smooth p d f
  have sm : ∑ x, s x = ∑ x, f x := smooth_sum p d f hp
  have one := energy_lower s
  have two := energy_lower (fairShift s z)
  rw [fairShift_sum, sm] at two
  rw [sm] at one
  refine ⟨one,?_⟩
  change _ ≤ _*((corr s 0+corr s z)/2)
  rw [← fairShift_energy]
  linarith only [two]

/-- Ragged lengths  m+1,m  give a nonnegative mixture of the same two
energies, even when the two owner types have different multiplicities. -/
theorem ragged_mixture (m t C J : ℝ) :
    (m+1)*((1-2*t*(1-t))*C+2*t*(1-t)*J)+m*(2*t*(1-t)*C+(1-2*t*(1-t))*J) =
    (1-2*t)^2*C + (2*m+4*t*(1-t))*((C+J)/2) := by ring

end Shellsort.JK.TwoFirst
end
