import PhysicalHighClock

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode Shellsort.JK.Abel
open scoped BigOperators
variable {g : ℕ} [NeZero g] {n N : ℕ}

/-- The geometric energy of a mode before assigning row lengths. -/
def frequencyEnergy (k : Frequency N g) : ℝ :=
  ∑ s, attenuation (((N+1:ℕ):ZMod g)*k s)

theorem separate_lengths (i : Fin n) (k : Frequency N g) :
    ((n/(N+1)-1:ℕ):ℝ)*frequencyEnergy k≤energy i k := by
  unfold frequencyEnergy energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_right _ (attenuation_nonneg _)
  exact_mod_cast exponent_min i s

/-- At the quarter-clock boundary every input length can use the same
finite frequency sum, indexed only by its gaps and label. -/
def ownerConstant (N g ell : ℕ) [NeZero g] (o : Fin (N+1)) : ℝ :=
  ∑ k ∈ ({0}:Finset (Frequency N g))ᶜ,
    ‖productCoeff k (markedPayoff o (physicalMask (g:=g) (N+1) ell)
      (fun j => (bill (N+1) g ell j : ℂ)))‖ *
        Real.exp (-((g:ℝ)^2/4)*frequencyEnergy k)

def uniformConstant (N g : ℕ) [NeZero g] : ℝ :=
  (∑ ell ∈ (range g).erase 0, univ.sup' univ_nonempty (ownerConstant N g ell))/(g:ℝ)

theorem uniform_quarter_prefactor (hn : 0<n) (ap : 0<commonScale n N g) :
    heatTail n N g (1/(4*commonScale n N g)) ≤ uniformConstant N g := by
  let b : ℝ := (n/(N+1)-1:ℕ)
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have bp : 0<b := (div_pos_iff_of_pos_right (sq_pos_of_pos gp)).mp ap
  have per (i : Fin n) (ell : ℕ) :
      (∑ k ∈ ({0}:Finset (Frequency N g))ᶜ, ‖coeff ell i (bill (N+1) g ell) k‖*
        Real.exp (-(1/(4*commonScale n N g))*energy i k)) ≤
        univ.sup' univ_nonempty (ownerConstant N g ell) := by
    apply le_trans _ (le_sup' (ownerConstant N g ell) (mem_univ (owner N i)))
    unfold ownerConstant
    apply sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have len : b*frequencyEnergy k≤energy i k := separate_lengths i k
    have positive := mul_le_mul_of_nonneg_left len (by positivity : 0≤(g:ℝ)^2/(4*b))
    have id : -(1/(4*commonScale n N g))= -((g:ℝ)^2/(4*b)) := by
      change -(1/(4*(b/(g:ℝ)^2)))=_
      field_simp
    rw [id]
    have id2 : (g:ℝ)^2/(4*b)*(b*frequencyEnergy k)=(g:ℝ)^2/4*frequencyEnergy k := by
      field_simp
    rw [id2] at positive
    linarith
  unfold heatTail averageArcs uniformConstant
  let M := ∑ ell ∈ (range g).erase 0, univ.sup' univ_nonempty (ownerConstant N g ell)
  calc
    _ ≤ (∑ _i : Fin n, M)/((n:ℝ)*g) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro i _
      exact sum_le_sum (fun ell _ => per i ell)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (n:ℝ)*M/((n:ℝ)*g)=M/g
      field_simp

/-- This lower bound has no dependence on n in its prefactor. All 83 finite
pairs share the explicit exponent and use their own finite gap-only constant. -/
theorem uniform_actual_high_clock (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=commonScale n N g) (ap : 0<a) (t : ℝ) (high : 1/4≤a*t*(1-t)) :
    -uniformConstant N g*Real.exp (-((194:ℝ)/5)*(a*t*(1-t)-1/4)) ≤ signedProfile n (N+1) g t := by
  apply le_trans _ (actual_quarter_clock_bound hn hc hg a ha ap t high)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply neg_le_neg
  subst a
  exact uniform_quarter_prefactor hn ap

end Shellsort.JK.Spectrum
end
