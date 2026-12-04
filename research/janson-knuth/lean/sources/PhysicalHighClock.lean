import FrequencyGap
import SpectrumReference

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Shellsort.JK.Abel
open scoped BigOperators
variable {g : ℕ} [NeZero g] {n N : ℕ}

def commonScale (n N g : ℕ) : ℝ := ((n/(N+1)-1:ℕ):ℝ)/(g:ℝ)^2

/-- Full nonzero-frequency heat sum evaluated at an arbitrary nonnegative
clock parameter. It includes the genuine slot and arc multipliers, retain
lengths, owner labels, and normalization. -/
def heatTail (n N g : ℕ) [NeZero g] (u : ℝ) : ℝ := averageArcs n g fun i ell =>
  ∑ k ∈ ({0}:Finset (Frequency N g))ᶜ, ‖coeff ell i (bill (N+1) g ell) k‖*Real.exp (-u*energy i k)

theorem tail_as_heat (n N g : ℕ) [NeZero g] (t : ℝ) :
    tailCost (zeroCuts n N g) t=heatTail n N g (t*(1-t)) := by
  unfold heatTail tailCost zeroCuts tailArc
  rw [neg_mul]

theorem heatTail_nonneg (n N g : ℕ) [NeZero g] (u : ℝ) : 0≤heatTail n N g u := by
  unfold heatTail averageArcs
  positivity

private theorem cooled_mode (hc : (N+1).Coprime g) (hg : 25≤g) (i : Fin n) (ell : ℕ)
    (k : Frequency N g) (nz : k≠0) {v u : ℝ} (vu : v≤u) :
    ‖coeff ell i (bill (N+1) g ell) k‖*Real.exp (-u*energy i k) ≤
    Real.exp (-((194:ℝ)/5)*commonScale n N g*(u-v))*
      (‖coeff ell i (bill (N+1) g ell) k‖*Real.exp (-v*energy i k)) := by
  by_cases mass : ∑ s,k s=0
  · have e := physical_rate hg hc i k mass nz
    have rate : (194:ℝ)/5*commonScale n N g≤energy i k := by
      unfold commonScale
      simpa [mul_div_assoc] using e
    have he : Real.exp (-u*energy i k) ≤ Real.exp (-((194:ℝ)/5)*commonScale n N g*(u-v))*
        Real.exp (-v*energy i k) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr rate) (sub_nonneg.mpr vu)]
    simpa only [mul_left_comm (Real.exp _) ‖_‖] using
      mul_le_mul_of_nonneg_left he (norm_nonneg (coeff ell i (bill (N+1) g ell) k))
  · rw [off_rotation_coeff _ _ _ _ mass]
    simp

theorem heatTail_cooling (hc : (N+1).Coprime g) (hg : 25≤g) {v u : ℝ} (vu : v≤u) :
    heatTail n N g u ≤ Real.exp (-((194:ℝ)/5)*commonScale n N g*(u-v))*heatTail n N g v := by
  let a := Real.exp (-((194:ℝ)/5)*commonScale n N g*(u-v))
  unfold heatTail averageArcs
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro ell _
  apply sum_le_sum
  intro k hk
  have nz : k≠0 := by simpa using (Finset.mem_compl.mp hk)
  exact cooled_mode hc hg i ell k nz vu

/-- The actual reflected physical profile has an unconditionally exponentially
decaying absolute tail at the compact theorem's required rate. Each supplied
endpoint prefactor can be audited separately as this explicit finite heat sum. -/
theorem physical_high_envelope (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (t v : ℝ) (vt : v≤t*(1-t)) :
    |signedProfile n (N+1) g t| ≤ Real.exp (-((194:ℝ)/5)*commonScale n N g*(t*(1-t)-v))*
      heatTail n N g v := by
  apply (actual_profile_zero_tail hn hc t).trans
  rw [tail_as_heat]
  exact heatTail_cooling hc hg vt

/-- At the exact cutoff x=1/4 the exponent is the one integrated by LongTail.
The prefactor is a fully specified sum over finite physical frequencies. -/
theorem actual_quarter_clock_bound (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=commonScale n N g) (ap : 0<a) (t : ℝ) (high : 1/4≤a*t*(1-t)) :
    -heatTail n N g (1/(4*a))*Real.exp (-((194:ℝ)/5)*(a*t*(1-t)-1/4)) ≤
      signedProfile n (N+1) g t := by
  have v : 1/(4*a)≤t*(1-t) := (div_le_iff₀ (by positivity)).mpr (by linarith only [high])
  have e := (abs_le.mp (physical_high_envelope hn hc hg t (1/(4*a)) v)).1
  rw [←ha] at e
  have id : -((194:ℝ)/5)*a*(t*(1-t)-1/(4*a)) = -((194:ℝ)/5)*(a*t*(1-t)-1/4) := by
    field_simp
  rw [id] at e
  linarith

end Shellsort.JK.Spectrum
end
