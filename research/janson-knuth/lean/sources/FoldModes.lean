import FrequencyGap

/-! Fold the conjugate frequencies of a single physical source. Upper
bounding the central even mode twice is valid also at modulus two. -/
noncomputable section
namespace Shellsort.JK.FirstError
open Finset Real ZMod Spectrum
open scoped BigOperators
variable {g : ℕ} [NeZero g]

private theorem chord (j : ℕ) (small : 2*j ≤ g) :
    2*(j:ℝ)/g ≤ sin (π/g*j) := by
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have s : 2*(j:ℝ) ≤ g := by exact_mod_cast small
  have half : π/(g:ℝ)*j ≤ π/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ gp (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left s pi_pos.le]
  have l := Real.mul_le_sin (show 0≤π/(g:ℝ)*j by positivity) half
  convert l using 1
  field_simp

theorem sqrt_mode_sum_le (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    sqrt ((∑ k ∈ (univ : Finset (ZMod g)).erase 0, exp (-(m:ℝ)*t*(1-t)*attenuation k))/2) ≤
      ∑ j ∈ Ico 1 g, exp (-4*(m:ℝ)*(j:ℝ)^2/g^2*t*(1-t)) := by
  classical
  let w (j : ℕ) := exp (-4*(m:ℝ)*(j:ℝ)^2/g^2*t*(1-t))
  let S := (univ : Finset (ZMod g)).erase 0
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have mp : 0 ≤ (m:ℝ)*t*(1-t) := mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2)
  have bound {j : ℕ} {k : ZMod g} (sine : 2*(j:ℝ)/g ≤ sin (π/g*k.val)) :
      exp (-(m:ℝ)*t*(1-t)*attenuation k) ≤ w j ^ 2 := by
    rw [attenuation_sine]
    dsimp [w]
    rw [sq (Real.exp _), ← Real.exp_add, Real.exp_le_exp]
    have prod := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sine 2) mp
    field_simp at prod ⊢
    nlinarith only [prod]
  have row (k : ZMod g) (hk : k ∈ S) :
      exp (-(m:ℝ)*t*(1-t)*attenuation k) ≤ w k.val ^ 2 + w (-k).val ^ 2 := by
    have kn : k ≠ 0 := (mem_erase.mp hk).1
    let _ : NeZero k := ⟨kn⟩
    by_cases small : 2*k.val ≤ g
    · exact (bound (chord k.val small)).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have sub := ZMod.val_neg_of_ne_zero k
      have u : 2*(-k).val ≤ g := by have := k.val_lt; omega
      have c := chord (-k).val u
      have arg : π/(g:ℝ)*((-k).val:ℝ) = π-π/(g:ℝ)*k.val := by
        rw [sub,Nat.cast_sub k.val_lt.le]
        field_simp
      rw [arg,Real.sin_pi_sub] at c
      exact (bound c).trans (le_add_of_nonneg_left (sq_nonneg _))
  have maps (v : ZMod g → ZMod g) (inj : Function.Injective v) (zero : v 0=0) :
      (∑ k ∈ S, w (v k).val ^ 2) ≤ ∑ j ∈ Ico 1 g, w j ^ 2 := by
    let V := fun k => (v k).val
    have iv : Function.Injective V := (ZMod.val_injective g).comp inj
    change (∑ k ∈ S, w (V k) ^ 2) ≤ _
    have e : (∑ j ∈ S.image V, (fun a => w a ^ 2) j) = ∑ k ∈ S, (fun a => w a ^ 2) (V k) :=
      Finset.sum_image iv.injOn
    rw [← e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have nz : v k ≠ 0 := fun e => (mem_erase.mp hk).1 (inj (e.trans zero.symm))
      exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero _).not.mpr nz), (v k).val_lt⟩
    · intro i _ _; exact sq_nonneg _
  have sum := sum_le_sum row
  rw [sum_add_distrib] at sum
  have h1 := maps id Function.injective_id rfl
  have h2 := maps (fun k => -k) neg_injective neg_zero
  have total := (Ico 1 g).sum_sq_le_sq_sum_of_nonneg (f:=w) (fun j _ => (exp_pos _).le)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨sum_nonneg (fun j _ => (exp_pos _).le), ?_⟩
  dsimp only [id_eq] at h1
  change (∑ k ∈ S, _) / 2 ≤ (∑ j ∈ Ico 1 g, w j)^2
  linarith only [sum,h1,h2,total]

end Shellsort.JK.FirstError
end
