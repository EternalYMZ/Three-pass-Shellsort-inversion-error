import ModeDecay
import SourceMultiplier

noncomputable section
namespace Shellsort.JK.Spectrum
open Shellsort.JK.Mode Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g] {n N : ℕ}
abbrev Frequency (N g : ℕ) := Fin (N+1) → ZMod g

def owner (N : ℕ) {n : ℕ} (i : Fin n) : Fin (N+1) := ⟨i.val%(N+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def exponent (N : ℕ) {n : ℕ} (i : Fin n) (s : Fin (N+1)) : ℕ :=
  sourceTrialLength (n/(N+1)) (n%(N+1)) s.val - (if s=owner N i then 1 else 0)

def sourceFactor (u v : ZMod g) (b : ℕ) (t : ℝ) : ℂ :=
  stdAddChar v*(1-(t:ℂ)+(t:ℂ)*stdAddChar u)^b

def coeff (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (k : Frequency N g) : ℂ :=
  productCoeff k (markedPayoff (owner N i) (physicalMask (g:=g) (N+1) ell) (fun j => (f j:ℂ)))

def physicalMode (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (t : ℝ) (k : Frequency N g) : ℂ :=
  coeff ell i f k * ∏ s, sourceFactor (((N+1:ℕ):ZMod g)*k s) ((s.val:ZMod g)*k s) (exponent N i s) t

def energy (i : Fin n) (k : Frequency N g) : ℝ :=
  ∑ s, (exponent N i s : ℝ)*attenuation (((N+1:ℕ):ZMod g)*k s)

theorem sourceFactor_bound (u v : ZMod g) (b : ℕ) (t : ℝ) :
    ‖sourceFactor u v b t‖ ≤ Real.exp (-t*(1-t)*((b:ℝ)*attenuation u)) := by
  rw [sourceFactor,norm_mul,character_unit,one_mul,norm_pow]
  have p := pow_le_pow_left₀ (norm_nonneg _) (bernoulli_norm_exp t u) b
  rw [←Real.exp_nat_mul] at p
  convert p using 2
  ring

theorem physicalMode_bound (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (t : ℝ) (k : Frequency N g) :
    ‖physicalMode ell i f t k‖ ≤ ‖coeff ell i f k‖*Real.exp (-t*(1-t)*energy i k) := by
  rw [physicalMode,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ s, Real.exp (-t*(1-t)*((exponent N i s:ℝ)*attenuation (((N+1:ℕ):ZMod g)*k s))) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => sourceFactor_bound ..)
    _ = _ := by rw [←Real.exp_sum]; congr 1; unfold energy; rw [Finset.mul_sum]

theorem physicalArc_eq_series (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (t : ℝ) :
    (physicalArcAtThreshold N g ell i t f : ℂ) = ∑ k : Frequency N g, physicalMode ell i f t k :=
  physicalArcAtThreshold_exact_series (g:=g) ell i t f

def partialArc (K : Finset (Frequency N g)) (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (t : ℝ) : ℝ :=
  (∑ k ∈ K, physicalMode ell i f t k).re

def tailArc (K : Finset (Frequency N g)) (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Kᶜ, ‖coeff ell i f k‖*Real.exp (-t*(1-t)*energy i k)

/-- A truncation error on the actual physical arc, with the exact bin lengths,
the deleted owner and every discarded frequency retained in its rate. -/
theorem physical_arc_error (K : Finset (Frequency N g)) (ell : ℕ) (i : Fin n)
    (f : ℕ→ℝ) (t : ℝ) :
    |physicalArcAtThreshold N g ell i t f-partialArc K ell i f t|≤tailArc K ell i f t := by
  classical
  let v : Frequency N g→ℂ := physicalMode ell i f t
  have add := Finset.sum_add_sum_compl K v
  have actual := physicalArc_eq_series (N:=N) (g:=g) ell i f t
  change (physicalArcAtThreshold N g ell i t f : ℂ)=∑ k, v k at actual
  have re := congrArg Complex.re (add.trans actual.symm)
  simp only [Complex.add_re,Complex.ofReal_re] at re
  have eq : physicalArcAtThreshold N g ell i t f-partialArc K ell i f t =
      (∑ k ∈ Kᶜ, v k).re := by change _-(∑ k ∈ K,v k).re = _; linarith
  rw [eq]
  calc _ ≤ ‖∑ k ∈ Kᶜ,v k‖ := Complex.abs_re_le_norm _
       _ ≤ ∑ k ∈ Kᶜ, ‖v k‖ := norm_sum_le ..
       _ ≤ _ := Finset.sum_le_sum (fun k _ => physicalMode_bound ell i f t k)

end Shellsort.JK.Spectrum
end
