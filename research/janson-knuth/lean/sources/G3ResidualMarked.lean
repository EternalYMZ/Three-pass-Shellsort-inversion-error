import AssembleOperators
import FourFairReference
import G3ResidualExternal

noncomputable section
namespace Shellsort.JK.ThreePhase.Grouping

private theorem marked_single_value (L : ℕ) (t : ℝ) (f : Test) (x : ℕ) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0)] f x) = L*f x := by
  simp only [Fin.sum_univ_three,marked,full,step,weight,owner,hit,probability_closed]
  norm_num [color,rot]
  ring

def twoDrift (t : ℝ) (L M : ℕ) :=
  (L:ℝ)*partnerError t (L-1) M 0 2+M*partnerError t (M-1) L 2 0

theorem two_marked_value (L M : ℕ) (t : ℝ) (f : Test) (x : ℕ) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0),(M,2)] f x) =
      ((L:ℝ)+M)*step (1/3) f x + (f (x+1)-f x)*twoDrift t L M := by
  simp only [twoDrift,partnerError,Fin.sum_univ_three,marked,full,step,weight,owner,hit,probability_closed]
  norm_num [color,rot]
  ring

private theorem equal_pair_drift (l : ℕ) (t : ℝ) :
    twoDrift t (l+1) (l+1) = -((l:ℝ)+1)*normE (powerE t l)/6 := by
  simp only [twoDrift,partnerError,Nat.add_one_sub_one,Fin.sum_univ_three,Nat.cast_add,Nat.cast_one,
    probability_closed,powerE]
  norm_num [color,rot,normE,start,mulE]
  ring

private theorem terminal_slope (k : ℕ) :
    0 < fair (3*k) (charge (3*k+2)) 1 - fair (3*k) (charge (3*k+2)) 0 := by
  simp only [fair_charge,show (3*k+2)/3=k by omega]
  have slope := G3.cost_slope (3*k) k 0 (by omega)
  simp only [Nat.zero_add,Nat.sub_zero] at slope
  rw [slope]
  by_cases hk : k=0
  · simp [hk,G3.lowerTail]
  have lower := G3.strict_median_mass (show 1≤k by omega)
  have next := G3.tail_next_trial (3*k-1) (k-1)
  rw [show 3*k-1+1=3*k by omega,show k-1+1=k by omega] at next
  have p : 0 ≤ G3.mass (3*k-1) (k-1) := by unfold G3.mass G3.binWeight; positivity
  linarith

private theorem pair_ref (k : ℕ) :
    step (1/3) (fair (3*k) (charge (3*k+2))) 0 = referenceArc (3*k+2) 3 1 := by
  change fair (3*k+1) (charge (3*k+2)) 0 = _
  simpa only [show 3*k+2-1=3*k+1 by omega] using fair_charge_reference (3*k+2)

/-- A nonempty pair of equal-length residual rows is strictly favorable. -/
theorem marked_equal_pair_strict {L : ℕ} (hL : 0<L) (k : ℕ) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0),(L,2)]
        (fair (3*k) (charge (3*k+2))) 0) < ((L:ℝ)+L)*referenceArc (3*k+2) 3 1 := by
  rw [two_marked_value,pair_ref]
  cases L with
  | zero => omega
  | succ l =>
    rw [equal_pair_drift]
    have nn : 0<normE (powerE t l) := by
      rw [←norm_eval,power_eval,phase_norm_sq]
      exact pow_pos (b_range ht).1 _
    have drift : -((l:ℝ)+1)*normE (powerE t l)/6 < 0 := by
      have a := mul_pos (show 0<(l:ℝ)+1 by positivity) nn
      linarith
    linarith [mul_neg_of_pos_of_neg (terminal_slope k) drift]

private theorem marked_equal_pair_le (L k : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0),(L,2)]
        (fair (3*k) (charge (3*k+2))) 0) ≤ ((L:ℝ)+L)*referenceArc (3*k+2) 3 1 := by
  by_cases hl : 0<L
  · exact (marked_equal_pair_strict hl k ht).le
  · have h0 : L=0 := by omega
    simp [h0,two_marked_value,twoDrift]

/-- The mixed pair is strictly favorable even when the short row is empty. -/
theorem marked_split_pair_strict (m k : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(m+1,0),(m,2)]
        (fair (3*k) (charge (3*k+2))) 0) < (((m+1:ℕ):ℝ)+m)*referenceArc (3*k+2) 3 1 := by
  rw [two_marked_value,pair_ref]
  have d : twoDrift t (m+1) m < 0 := by
    simpa [twoDrift,Nat.add_one_sub_one] using two_split_owner_strict ht m
  linarith [mul_neg_of_pos_of_neg (terminal_slope k) d]

private theorem singlet_terminal (h L : ℕ) (t : ℝ) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0)]
      (fair (h-1) (charge h)) 0) = (sourceWeight [(L,0)]:ℝ)*referenceArc h 3 1 := by
  rw [marked_single_value,fair_charge_reference]
  simp [sourceWeight]

private theorem pair_terminal (h L M : ℕ) (h₂ : h%3=2) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) (types : L=M ∨ L=M+1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0),(M,2)]
      (fair (h-2) (charge h)) 0) ≤ (sourceWeight [(L,0),(M,2)]:ℝ)*referenceArc h 3 1 := by
  let k := h/3
  have repr : h=3*k+2 := by dsimp [k]; omega
  rw [show h-2=3*k by omega,repr]
  have mass_eq : (sourceWeight [(L,0),(M,2)]:ℝ)=(L:ℝ)+M := by simp [sourceWeight]
  rw [mass_eq]
  rcases types with same|next
  · rw [same]; exact marked_equal_pair_le _ _ ht
  · rw [next]; exact (marked_split_pair_strict _ _ ht).le

private theorem pair_terminal_strict (h L M : ℕ) (h₂ : h%3=2) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) (types : L=M ∨ L=M+1) (pos : 0<sourceWeight [(L,0),(M,2)]) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) [(L,0),(M,2)]
      (fair (h-2) (charge h)) 0) < (sourceWeight [(L,0),(M,2)]:ℝ)*referenceArc h 3 1 := by
  let k := h/3
  have repr : h=3*k+2 := by dsimp [k]; omega
  rw [show h-2=3*k by omega,repr]
  have mass_eq : (sourceWeight [(L,0),(M,2)]:ℝ)=(L:ℝ)+M := by simp [sourceWeight]
  rw [mass_eq]
  simp [sourceWeight] at pos
  rcases types with same|next
  · rw [same]; exact marked_equal_pair_strict (by omega) _ ht
  · rw [next]; exact marked_split_pair_strict _ _ ht

private theorem physical_four_strict (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (h₁ : h%3=1) (r₂ : n%h%3=2) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (residual n h)
      (fair (h-(residual n h).length) (charge h)) 0) <
         (sourceWeight (residual n h):ℝ)*referenceArc h 3 1 := by
  have rows := residual_explicit n h hh hc
  dsimp only at rows
  simp only [h₁,↓reduceIte] at rows
  let k := h/3
  have repr : 3*k+1=h := by dsimp [k]; omega
  have sel : n%(3*k+1)%3=2 := by rw [repr]; exact r₂
  have four := marked_physical_four_lt_reference sel ht
  dsimp only at four
  rw [repr,rows.2.2 r₂] at four
  rw [rows.2.2 r₂]
  have mw : (sourceWeight [(n/h+1,0),(n/h+1,1),(n/h,2),(n/h,0)]:ℝ)=4*((n/h:ℕ):ℝ)+2 := by
    simp [sourceWeight]; ring
  rw [mw]
  exact four

theorem real_residual_marked_le (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (residual n h)
      (fair (h-(residual n h).length) (charge h)) 0) ≤
         (sourceWeight (residual n h):ℝ)*referenceArc h 3 1 := by
  have rows := residual_explicit n h hh hc
  dsimp only at rows
  have rs : n%h%3=0 ∨ n%h%3=1 ∨ n%h%3=2 := by omega
  by_cases h₁ : h%3=1
  · simp only [h₁,↓reduceIte] at rows
    rcases rs with r₀|r₁|r₂
    · rw [rows.1 r₀]; exact (singlet_terminal h _ t).le
    · rw [rows.2.1 r₁]; exact (singlet_terminal h _ t).le
    · exact (physical_four_strict n h hh hc ht h₁ r₂).le
  · simp only [h₁,↓reduceIte] at rows
    have hnot : h%3≠0 := by
      intro hzero
      have dvd := Nat.dvd_gcd ((Nat.dvd_iff_mod_eq_zero).2 hzero) (dvd_refl 3)
      rw [hc.gcd_eq_one] at dvd
      omega
    have h₂ : h%3=2 := by omega
    rcases rs with r₀|r₁|r₂
    · rw [rows.1 r₀]; exact pair_terminal _ _ _ h₂ ht (Or.inl rfl)
    · rw [rows.2.1 r₁]; exact pair_terminal _ _ _ h₂ ht (Or.inr rfl)
    · rw [rows.2.2 r₂]; exact pair_terminal _ _ _ h₂ ht (Or.inl rfl)

theorem real_residual_marked_strict (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (shape : (residual n h).length=2 ∨ (residual n h).length=4)
    (positive : 0<sourceWeight (residual n h)) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (residual n h)
      (fair (h-(residual n h).length) (charge h)) 0) <
         (sourceWeight (residual n h):ℝ)*referenceArc h 3 1 := by
  have rows := residual_explicit n h hh hc
  dsimp only at rows
  have rs : n%h%3=0 ∨ n%h%3=1 ∨ n%h%3=2 := by omega
  by_cases h₁ : h%3=1
  · simp only [h₁,↓reduceIte] at rows
    rcases rs with r₀|r₁|r₂
    · simp [rows.1 r₀] at shape
    · simp [rows.2.1 r₁] at shape
    · exact physical_four_strict n h hh hc ht h₁ r₂
  · simp only [h₁,↓reduceIte] at rows
    have hnot : h%3≠0 := by
      intro hzero
      have dvd := Nat.dvd_gcd ((Nat.dvd_iff_mod_eq_zero).2 hzero) (dvd_refl 3)
      rw [hc.gcd_eq_one] at dvd
      omega
    have h₂ : h%3=2 := by omega
    rcases rs with r₀|r₁|r₂
    · rw [rows.1 r₀] at positive ⊢
      exact pair_terminal_strict _ _ _ h₂ ht (Or.inl rfl) positive
    · rw [rows.2.1 r₁] at positive ⊢
      exact pair_terminal_strict _ _ _ h₂ ht (Or.inr rfl) positive
    · rw [rows.2.2 r₂] at positive ⊢
      exact pair_terminal_strict _ _ _ h₂ ht (Or.inl rfl) positive

end Shellsort.JK.ThreePhase.Grouping
end

#print axioms Shellsort.JK.ThreePhase.Grouping.marked_equal_pair_strict
#print axioms Shellsort.JK.ThreePhase.Grouping.marked_split_pair_strict
#print axioms Shellsort.JK.ThreePhase.Grouping.real_residual_marked_le
#print axioms Shellsort.JK.ThreePhase.Grouping.real_residual_marked_strict
