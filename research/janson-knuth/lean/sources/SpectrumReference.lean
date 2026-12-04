import SpectrumProfile

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode Shellsort.JK.Certified Shellsort.JK.Abel
open scoped BigOperators
variable {g : ℕ} [NeZero g] {n N : ℕ}

theorem zero_coefficient (hc : (N+1).Coprime g) (ell : ℕ) (hl : ell≤g) (i : Fin n) :
    coeff ell i (bill (N+1) g ell) (0 : Frequency N g) = (referenceArc (N+1) g ell : ℂ) := by
  let q : ℝ := ell/g
  let f := bill (N+1) g ell
  have eq := physical_marked_count_fourier (g:=g) (N+1) ell hc hl (0 : Frequency N g) (owner N i) f
  simp only [Pi.zero_apply,activeCount,ite_true,Finset.prod_const_one,Finset.sum_const_zero,
    Nat.sub_zero,Function.iterate_zero,id_eq,one_mul] at eq
  change productCoeff (0 : Frequency N g) (markedPayoff (owner N i)
      (physicalMask (g:=g) (N+1) ell) (fun j => (f j:ℂ)))=_
  rw [eq]
  apply congrArg (fun x : ℝ => (x:ℂ))
  change trialExpectation (List.replicate N q) f = mean
    (productWeight fun _s : Fin N => bernoulliWeight q) (fun z => f (bitCount z))
  rw [product_eq_trialExpectation,List.ofFn_const]

theorem off_rotation_coeff (ell : ℕ) (i : Fin n) (f : ℕ→ℝ) (k : Frequency N g)
    (off : ∑ s,k s≠0) : coeff ell i f k=0 := by
  unfold coeff
  rw [marked_rotation_selection,ite_eq_right off]

def zeroCuts (n N g : ℕ) : Cuts n N g := fun _ _ => {0}

theorem zero_arc (hc : (N+1).Coprime g) (ell : ℕ) (hl : ell≤g) (i : Fin n) (t : ℝ) :
    partialArc ({0} : Finset (Frequency N g)) ell i (bill (N+1) g ell) t=referenceArc (N+1) g ell := by
  unfold partialArc physicalMode
  simp only [sum_singleton,zero_coefficient hc ell hl i,Pi.zero_apply,mul_zero,
    sourceFactor,AddChar.map_zero_eq_one,mul_one,sub_add_cancel,one_pow,prod_const_one,
    Complex.ofReal_re]

theorem reference_zero_modes (hn : 0<n) (hc : (N+1).Coprime g) (t : ℝ) :
    partialCost (zeroCuts n N g) t=2*psi (N+1) g/g := by
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have gp : (g:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne g)
  unfold partialCost averageArcs zeroCuts
  have arc (i : Fin n) : (∑ ell ∈ (range g).erase 0, partialArc ({0}:Finset (Frequency N g)) ell i
      (bill (N+1) g ell) t) = ∑ ell∈(range g).erase 0,referenceArc (N+1) g ell :=
    sum_congr rfl (fun ell hm => zero_arc hc ell (mem_range.mp (mem_erase.mp hm).2).le i t)
  simp_rw [arc]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold psi
  field_simp

theorem actual_profile_zero_tail (hn : 0<n) (hc : (N+1).Coprime g) (t : ℝ) :
    |signedProfile n (N+1) g t| ≤ tailCost (zeroCuts n N g) t := by
  have e := signed_profile_error (zeroCuts n N g) t
  simp only [partialProfile,reference_zero_modes hn hc] at e
  rwa [show 2*psi (N+1) g/g-(2*psi (N+1) g/g+2*psi (N+1) g/g)/2=0 by ring,sub_zero] at e

end Shellsort.JK.Spectrum
end
