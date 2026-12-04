import AllLengthRemainder
import LogarithmicSource
import DescendingBox

noncomputable section
namespace Shellsort.JK
open Real

def sourceDenominator (h g : ℕ) : ℝ := if h<32 then 40 else if g<6 then 17 else 16

private theorem source_denominator_bound {h g : ℕ} (hh : 2≤h) (hg : 4≤g) :
    1 ≤ sourceDenominator h g ∧ (g:ℝ)*sqrt h/(sourceDenominator h g)≤psi h g := by
  unfold sourceDenominator
  split
  · exact ⟨by norm_num,psi_sqrt_lower hh (by omega)⟩
  · split
    · exact ⟨by norm_num,psi_seventeenth (by omega) hg⟩
    · exact ⟨by norm_num,psi_sixteenth (by omega) (by omega)⟩

def OrderedSourceRemainder (n h g : ℕ) : Prop :=
  let B := sourceDenominator h g
  let u := 1+log ((g:ℝ)*sqrt (sqrt h))
  DeepSourceRemainder n h g ∧ (h<g ∨ h<2^72) ∧
    sqrt h < 3*B+12*B^3*(g:ℝ)^2*u ∧ (h<g ∨ sqrt h < 3*B+384*B^5*u)

theorem actual_sign_outside_ordered_source_remainder {n h g : ℕ} (hn : 0<n) (hh : 0<h)
    (hg : 0<g) (hc : h.Coprime g) (reg : ¬OrderedSourceRemainder n h g) :
    meanLast n h g ≤ n*psi h g := by
  by_cases old : DeepSourceRemainder n h g
  · have h₁ := old.1.1
    have g₁ := old.1.2.1
    let B := sourceDenominator h g
    let u := 1+log ((g:ℝ)*sqrt (sqrt h))
    have floor := source_denominator_bound (show 2≤h by omega) g₁
    by_cases box : g≤h ∧ 2^72≤h
    · exact descending_all_length_four g₁ box.1 hc box.2
    by_cases logarithmic : 3*B+12*B^3*(g:ℝ)^2*u ≤ sqrt h
    · exact all_length_logarithmic_sign (by omega) (by omega) hc B floor.1 floor.2 logarithmic
    by_cases desc : g≤h ∧ 3*B+384*B^5*u ≤ sqrt h
    · exact descending_logarithmic_sign (by omega) (by omega) desc.1 hc B floor.1 floor.2 desc.2
    apply False.elim
    apply reg
    change DeepSourceRemainder n h g ∧ _ ∧ sqrt h < 3*B+12*B^3*(g:ℝ)^2*u ∧
      (h<g ∨ sqrt h < 3*B+384*B^5*u)
    refine ⟨old,by omega,lt_of_not_ge logarithmic,?_⟩
    by_cases d : g≤h
    · exact Or.inr (lt_of_not_ge (fun e => desc ⟨d,e⟩))
    · exact Or.inl (by omega)
  · exact actual_sign_outside_deep_source_remainder hn hh hg hc old

theorem conjecture_iff_ordered_source_remainder : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → h.Coprime g → OrderedSourceRemainder n h g →
      meanLast n h g ≤ n*psi h g := by
  constructor
  · intro all n h g hn hc rest
    exact all n h g hn (by have := rest.1.1.1; omega) (by have := rest.1.1.2.1; omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : OrderedSourceRemainder n h g
    · exact pending n h g hn hc reg
    · exact actual_sign_outside_ordered_source_remainder hn hh hg hc reg

theorem descending_remaining_box {n h g : ℕ} (reg : OrderedSourceRemainder n h g) (desc : g≤h) :
    4≤g ∧ g≤h ∧ h<2^72 ∧ g<n := by
  have box := reg.2.1
  exact ⟨reg.1.1.2.1,desc,by omega,reg.1.1.2.2.1⟩

end Shellsort.JK
