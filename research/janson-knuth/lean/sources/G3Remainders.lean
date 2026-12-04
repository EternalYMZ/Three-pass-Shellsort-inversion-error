import G3Regular

noncomputable section
namespace Shellsort.JK.ThreePhase

/-- Pay a test of two nonowner Bernoulli hits after uniform global rotation. -/
def externalTwo (t : ℝ) (l₀ l₁ : ℕ) (s₀ s₁ : Fin 3) (f₀ f₁ f₂ : ℝ) :=
  (∑ j : Fin 3, Shellsort.JK.G3.pair (residue t l₀ s₀ j) (residue t l₁ s₁ j) f₀ f₁ f₂)/3

theorem two_equal_external (t : ℝ) (m : ℕ) (f₀ f₁ f₂ : ℝ) :
    Shellsort.JK.G3.pair (1/3) (1/3) f₀ f₁ f₂ - externalTwo t m m 0 1 f₀ f₁ f₂ =
      normE (powerE t m)/9*(f₀-2*f₁+f₂) := by
  unfold externalTwo
  simp only [probability_closed,Fin.sum_univ_three]
  norm_num [Shellsort.JK.G3.pair,rot,normE]
  ring

theorem two_split_external (t : ℝ) (m : ℕ) (f₀ f₁ f₂ : ℝ) :
    Shellsort.JK.G3.pair (1/3) (1/3) f₀ f₁ f₂ - externalTwo t (m+1) m 0 2 f₀ f₁ f₂ =
      normE (powerE t m)/9*(f₀-2*f₁+f₂) := by
  unfold externalTwo
  simp only [probability_closed,Fin.sum_univ_three,powerE]
  norm_num [Shellsort.JK.G3.pair,rot,normE,mulE,start]
  ring

/-- Difference between the partner's hit probability at the true owner's
two targets and the common fair probability. Both trial counts are explicit. -/
def partnerError (t : ℝ) (ownerTrials otherTrials : ℕ) (ownerStart otherStart : Fin 3) :=
  ∑ j : Fin 3, (residue t ownerTrials ownerStart j +
      residue t ownerTrials ownerStart (color (j.val+2)))/2 *
    (residue t otherTrials otherStart j-1/3)

theorem two_equal_owners (t : ℝ) (l : ℕ) :
    (partnerError t l (l+1) 0 1 + partnerError t l (l+1) 1 0)/2 =
      -normE (powerE t l)/12 := by
  unfold partnerError
  simp only [probability_closed,Fin.sum_univ_three,powerE]
  norm_num [color,rot,normE,mulE,start]
  ring

theorem long_owner_short_partner (t : ℝ) (m : ℕ) :
    partnerError t m m 0 2 = -normE (powerE t m)/3 := by
  unfold partnerError
  simp only [probability_closed,Fin.sum_univ_three]
  norm_num [color,rot,normE]
  ring

theorem short_owner_long_partner (t : ℝ) (l : ℕ) :
    partnerError t l (l+2) 2 0 = normE (powerE t l)*(B t-1/2)/3 := by
  unfold partnerError
  simp only [probability_closed,Fin.sum_univ_three,powerE]
  norm_num [color,rot,normE,mulE,start,B,tau]
  ring

theorem two_split_owner_total (t : ℝ) (m : ℕ) :
    ((m:ℝ)+1)*partnerError t m m 0 2 + m*partnerError t (m-1) (m+1) 2 0 =
      -(B t^m + m/2*B t^(m-1))/3 := by
  cases m with
  | zero => simp [long_owner_short_partner,powerE,normE]
  | succ l =>
    rw [long_owner_short_partner,Nat.add_one_sub_one,short_owner_long_partner]
    have mod_sq (i : ℕ) : normE (powerE t i)=B t^i := by
      rw [←norm_eval,power_eval,phase_norm_sq]
    simp only [mod_sq,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem two_split_owner_strict {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (m : ℕ) :
    ((m:ℝ)+1)*partnerError t m m 0 2 + m*partnerError t (m-1) (m+1) 2 0 < 0 := by
  rw [two_split_owner_total]
  have b := (b_range ht).1
  have h : 0<(B t^m + m/2*B t^(m-1)) := by positivity
  linarith

end Shellsort.JK.ThreePhase
end

#print axioms Shellsort.JK.ThreePhase.two_split_owner_strict
