import PhysicalRationalBudget
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset
open scoped BigOperators

def countLaw {L : ℕ} (p : Fin L → ℝ) (f : ℕ → ℝ) : ℝ :=
  mean (productWeight (fun j => bernoulliWeight (p j))) (fun z => f (bitCount z))

def binLaw (L : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ := countLaw (fun _ : Fin L => p) f

private theorem mean_lin {L : ℕ} (p : Fin L → ℝ) (a b : ℝ) (f h : ℕ → ℝ) :
    countLaw p (fun j => a*f j+b*h j) = a*countLaw p f+b*countLaw p h := by
  unfold countLaw mean
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro z _ <;> ring

/-- Uniformisation of unequal independent Bernoulli trials controls an arbitrary
test function by its second difference, with the exact excess of second moments. -/
theorem matched_law_error {L : ℕ} (p : Fin L → ℝ) (q C : ℝ)
    (hp : ∀ j,p j∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1) (hm : ∑ j,p j=(L:ℝ)*q)
    (f : ℕ → ℝ) (curv : ∀ j, |f j-2*f (j+1)+f (j+2)|≤C) :
    |countLaw p f-binLaw L q f| ≤ (C/2)*∑ j,(p j-q)^2 := by
  let quad := fun j : ℕ => (j:ℝ)^2
  have diff := bernoulli_second_moment_gap p q hm
  change countLaw (fun _ : Fin L => q) quad-countLaw p quad=∑ j,(p j-q)^2 at diff
  have est (s : ℝ) (hs : s=1 ∨ s= -1) :=
    bernoulli_convex_order p q hp hq hm (fun j => (C/2)*quad j+s*f j) (by
      intro j
      have v := abs_le.mp (curv j)
      dsimp [quad]
      push_cast
      rcases hs with h | h <;> subst s <;> nlinarith only [v.1,v.2])
  have plus := est 1 (Or.inl rfl)
  have minus := est (-1) (Or.inr rfl)
  change countLaw p (fun j => C/2*quad j+1*f j)≤countLaw (fun _ : Fin L => q) (fun j => C/2*quad j+1*f j) at plus
  change countLaw p (fun j => C/2*quad j+(-1)*f j)≤countLaw (fun _ : Fin L => q) (fun j => C/2*quad j+(-1)*f j) at minus
  rw [mean_lin,mean_lin] at plus minus
  rw [←diff]
  unfold binLaw
  apply abs_le.mpr
  constructor <;> linarith only [plus,minus]

private theorem trial_zero_padding (qs : List ℝ) (k : ℕ) (f : ℕ → ℝ) :
    trialExpectation (qs++List.replicate k 0) f = trialExpectation qs f := by
  induction qs generalizing f with
  | nil =>
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      have id0 : trialStep 0 f=f := by funext j; simp [trialStep]
      simpa only [List.nil_append,List.replicate_succ,trialExpectation,id0] using ih f
  | cons x xs ih => exact ih (trialStep x f)

private def padded (m k : ℕ) (p : ℝ) : Fin (m+k) → ℝ := Fin.addCases (fun _ => p) (fun _ => 0)

private theorem pad_law (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    countLaw (padded m k p) f=binLaw m p f := by
  unfold binLaw countLaw
  rw [product_eq_trialExpectation,product_eq_trialExpectation,List.ofFn_add]
  have left (j : Fin m) : padded m k p (Fin.castLE (Nat.le_add_right m k) j)=p :=
    by change padded m k p (Fin.castAdd k j)=p; simp [padded]
  have right (j : Fin k) : padded m k p (Fin.natAdd m j)=0 := by simp [padded]
  simp only [left,right,List.ofFn_const,trial_zero_padding]

/-- At a fixed expected number s of successes, comparing any two source
lengths costs exactly their change in reciprocal length times s²C/2. -/
theorem binomial_length_error {m M : ℕ} (mp : 0<m) (mM : m≤M) {s C : ℝ}
    (s0 : 0≤s) (sm : s≤m) (f : ℕ → ℝ)
    (curv : ∀ j, |f j-2*f (j+1)+f (j+2)|≤C) :
    |binLaw m (s/m) f - binLaw M (s/M) f| ≤
      (C/2)*s^2*(1/(m:ℝ)-1/(M:ℝ)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mM
  let p := s/(m:ℝ)
  let q := s/((m+k:ℕ):ℝ)
  have mpos : (0:ℝ)<m := by exact_mod_cast mp
  have Mpos : (0:ℝ)<(m+k:ℕ) := by exact_mod_cast (show 0<m+k by omega)
  have punit : p∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg s0 mpos.le,(div_le_one mpos).mpr sm⟩
  have qunit : q∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg s0 Mpos.le,(div_le_one Mpos).mpr (by exact sm.trans (by simp))⟩
  have padok (j : Fin (m+k)) : padded m k p j∈Set.Icc (0:ℝ) 1 := by
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simpa [padded] using punit
    · simp [padded]
  have hm : ∑ j,padded m k p j=((m+k:ℕ):ℝ)*q := by
    rw [Fin.sum_univ_add]
    simp [padded,p,q]
    have acc : (0:ℝ)<m+k := by positivity
    field_simp
  have error := matched_law_error (padded m k p) q C padok qunit hm f curv
  rw [pad_law,Fin.sum_univ_add] at error
  have eq : (∑ j : Fin m,(padded m k p (Fin.castAdd k j)-q)^2) +
      (∑ j : Fin k,(padded m k p (Fin.natAdd m j)-q)^2) =
      s^2*(1/(m:ℝ)-1/((m+k:ℕ):ℝ)) := by
    simp only [padded,Fin.addCases_left,Fin.addCases_right,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,p,q]
    push_cast
    have pos : (0:ℝ)<m+k := by positivity
    field_simp
    ring
  rw [eq,←mul_assoc] at error
  exact error

end Shellsort.JK.Spectrum
end