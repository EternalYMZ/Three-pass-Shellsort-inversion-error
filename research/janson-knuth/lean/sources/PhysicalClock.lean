import UniformHighClock

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode Shellsort.JK.Abel
open scoped BigOperators
variable {n N g : ℕ} [NeZero g]

/-- Clock of the actual short source length. The marked source is charged separately. -/
def physicalScale (n N g : ℕ) : ℝ := ((n/(N+1):ℕ):ℝ)/(g:ℝ)^2

private theorem attenuation_le_two (v : ZMod g) : attenuation v ≤ 2 := by
  have lo := (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (character_unit v))).1
  unfold attenuation
  linarith

/-- Exactly one source row loses a Bernoulli trial when its pivot is removed. -/
theorem marked_energy_loss (i : Fin n) (k : Frequency N g) :
    ((n/(N+1):ℕ):ℝ)*frequencyEnergy k ≤ energy i k + attenuation (((N+1:ℕ):ZMod g)*k (owner N i)) := by
  let a (s : Fin (N+1)) := attenuation (((N+1:ℕ):ZMod g)*k s)
  have row (s : Fin (N+1)) :
      ((n/(N+1):ℕ):ℝ)*a s ≤ (exponent N i s:ℝ)*a s + (if s=owner N i then a s else 0) := by
    by_cases h : s=owner N i
    · simp only [h,ite_true]
      have e : n/(N+1) ≤ exponent N i (owner N i)+1 := by
        simp only [exponent,ite_true,sourceTrialLength]; split <;> omega
      have ee : ((n/(N+1):ℕ):ℝ) ≤ (exponent N i (owner N i):ℝ)+1 := by exact_mod_cast e
      simpa [add_mul] using mul_le_mul_of_nonneg_right ee (attenuation_nonneg _)
    · simp only [h,ite_false,add_zero]
      apply mul_le_mul_of_nonneg_right _ (attenuation_nonneg _)
      have e : n/(N+1) ≤ exponent N i s := by
        simp only [exponent,sourceTrialLength,h,ite_false,Nat.sub_zero]; split <;> omega
      exact_mod_cast e
  have total := sum_le_sum (s:=univ) (fun s _ => row s)
  simpa only [frequencyEnergy,energy,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',
    mem_univ,ite_true,a] using total

theorem rotation_frequency_gap (hc : (N+1).Coprime g) (hg : 25≤g)
    (k : Frequency N g) (nz : k≠0) (mass : ∑ s,k s=0) :
    (194:ℝ)/5/(g:ℝ)^2 ≤ frequencyEnergy k := by
  classical
  obtain ⟨a,ha⟩ : ∃ a,k a≠0 := by by_contra! H; exact nz (funext H)
  obtain ⟨b,hb,hne⟩ : ∃ b,k b≠0 ∧ b≠a := by
    by_contra! H
    have hs : ∑ s,k s=k a := sum_eq_single a (fun j _ hj => by
      by_contra h; exact hj (by simpa using H j h)) (by simp)
    exact ha (hs.symm.trans mass)
  let A (v : Fin (N+1)) := attenuation (((N+1:ℕ):ZMod g)*k v)
  have lo {v : Fin (N+1)} (hv : k v ≠ 0) : 2*(Real.sin (Real.pi/(g:ℝ)))^2 ≤ A v := by
    apply minimum_attenuation
    have u := (ZMod.isUnit_iff_coprime (N+1) g).mpr hc
    exact fun bad => hv (u.mul_left_cancel (bad.trans (mul_zero _).symm))
  have S : (∑ s ∈ ({b,a}:Finset (Fin (N+1))), A s) ≤ ∑ s, A s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => attenuation_nonneg _)
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hne),Finset.sum_singleton] at S
  change _ ≤ ∑ s,A s
  have pos : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have bound : (194:ℝ)/5/(g:ℝ)^2 ≤ 4*(Real.sin (Real.pi/g))^2 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith only [two_frequency_rate hg])
  linarith [lo ha,lo hb]

private theorem true_clock_mode (hc : (N+1).Coprime g) (hg : 25≤g)
    (i : Fin n) (ell : ℕ) (k : Frequency N g) (nz : k≠0) {u : ℝ} (up : 0≤u) (uq : u≤1/4)
    (high : 1/4 ≤ physicalScale n N g * u) :
    ‖coeff ell i (bill (N+1) g ell) k‖*Real.exp (-u*energy i k) ≤
      (Real.exp (1/2)*Real.exp (-((194:ℝ)/5)*(physicalScale n N g*u-1/4))) *
      (‖coeff ell i (bill (N+1) g ell) k‖ * Real.exp (-((g:ℝ)^2/4)*frequencyEnergy k)) := by
  by_cases mass : ∑ s,k s=0
  · have gp : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
    have rate := (div_le_iff₀ (by positivity : 0 < (g:ℝ)^2)).mp (rotation_frequency_gap hc hg k nz mass)
    have delta := mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr high)
    have changeClock : ((g:ℝ)^2)*physicalScale n N g=((n/(N+1):ℕ):ℝ) := by
      unfold physicalScale
      field_simp
    have loss := (marked_energy_loss i k).trans (add_le_add_right (attenuation_le_two _) _)
    have exc := mul_le_mul_of_nonneg_right loss up
    have expo : -u*energy i k ≤ 1/2+ -((194:ℝ)/5)*(physicalScale n N g*u-1/4)+ -((g:ℝ)^2/4)*frequencyEnergy k := by
      rw [←changeClock] at exc
      nlinarith only [exc,delta,uq]
    have exp := Real.exp_le_exp.mpr expo
    rw [Real.exp_add,Real.exp_add] at exp
    simpa only [mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left exp (norm_nonneg (coeff ell i (bill (N+1) g ell) k))
  · rw [off_rotation_coeff _ _ _ _ mass]
    simp


/-- On the original clock m/g², the signed, reflected physical cost is bounded
by one finite gap-only Fourier constant times exponential decay. The e^(1/2)
factor pays for the deleted marked trial and is independent of both gap sizes. -/
theorem actual_physical_clock_abs (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (high : 1/4 ≤ physicalScale n N g*(t*(1-t))) :
    |signedProfile n (N+1) g t| ≤
      (Real.exp (1/2)*uniformConstant N g)*Real.exp (-((194:ℝ)/5)*(physicalScale n N g*(t*(1-t))-1/4)) := by
  let u := t*(1-t)
  have up : 0≤u := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have uq : u≤1/4 := by dsimp [u]; nlinarith [sq_nonneg (t-1/2)]
  let C := Real.exp (1/2)*Real.exp (-((194:ℝ)/5)*(physicalScale n N g*u-1/4))
  let A (ell : ℕ) := univ.sup' univ_nonempty (ownerConstant N g ell)
  have C0 : 0≤C := by dsimp [C]; positivity
  have per (i : Fin n) (ell : ℕ) :
      (∑ k ∈ ({0}:Finset (Frequency N g))ᶜ, ‖coeff ell i (bill (N+1) g ell) k‖ *
        Real.exp (-u*energy i k)) ≤ C*A ell := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_sup' (ownerConstant N g ell) (mem_univ (owner N i))) C0)
    unfold ownerConstant
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    have nz : k≠0 := by simpa using (mem_compl.mp hk)
    exact true_clock_mode hc hg i ell k nz up uq high
  apply (actual_profile_zero_tail hn hc t).trans
  rw [tail_as_heat]
  have np : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have gp : (g:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne g)
  calc
    _ ≤ (∑ _i : Fin n, ∑ ell ∈ (range g).erase 0, C*A ell)/((n:ℝ)*g) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum (fun i _ => sum_le_sum (fun ell _ => per i ell))
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
      unfold uniformConstant
      dsimp only [C,A,u]
      field_simp

end Shellsort.JK.Spectrum
end
