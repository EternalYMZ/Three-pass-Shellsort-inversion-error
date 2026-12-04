import AllLengthSource
import SourceRemainder
import IdleFirstF09

noncomputable section
namespace Shellsort.JK

/-- Every fixed second gap leaves only finitely many possible first gaps.
The remaining array-length quantifier can still be unbounded. -/
def DeepSourceRemainder (n h g : ℕ) : Prop :=
  SourceRemainder n h g ∧ h < (1024000*g^3)^4 ∧ h < (192000*(n/h+1))^2 ∧
    (g<6 ∨ h<32 ∨ (h < (65536*g^3)^4 ∧ h < (12288*(n/h+1))^2)) ∧
    (h<n ∨ g<17 ∨ h<32 ∨ (g-16)^2*h < (64*g)^2)

theorem actual_sign_outside_deep_source_remainder {n h g : ℕ} (hn : 0<n) (hh : 0<h)
    (hg : 0<g) (hc : h.Coprime g) (reg : ¬DeepSourceRemainder n h g) :
    meanLast n h g ≤ n*psi h g := by
  by_cases old : SourceRemainder n h g
  · have hh' := old.1
    have hg' := old.2.1
    by_cases full : (1024000*g^3)^4 ≤ h
    · exact all_length_large_sources (by omega) (by omega) hc full
    by_cases dep : (192000*(n/h+1))^2 ≤ h
    · exact all_gaps_shallow_sign (by omega) (by omega) hc dep
    by_cases six : 6≤g ∧ 32≤h ∧ ((65536*g^3)^4 ≤ h ∨ (12288*(n/h+1))^2 ≤ h)
    · rcases six with ⟨a,b,c|d⟩
      · exact all_length_large_sources_six b a hc c
      · exact six_and_above_shallow_sign b a hc d
    by_cases first : n≤h ∧ 17≤g ∧ 32≤h ∧ (64*g)^2 ≤ (g-16)^2*h
    · exact idle_first_f09_sign first.1 first.2.1 first.2.2.1 first.2.2.2
    exact False.elim (reg ⟨old,by omega,by omega,by omega,by omega⟩)
  · exact actual_sign_outside_source_remainder hn hh hg hc old

theorem conjecture_iff_deep_source_remainder : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → h.Coprime g → DeepSourceRemainder n h g →
      meanLast n h g ≤ n*psi h g := by
  constructor
  · intro all n h g hn hc rest
    exact all n h g hn (by have := rest.1.1; omega) (by have := rest.1.2.1; omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : DeepSourceRemainder n h g
    · exact pending n h g hn hc reg
    · exact actual_sign_outside_deep_source_remainder hn hh hg hc reg

theorem effective_idle_first_box {n h g : ℕ} (reg : DeepSourceRemainder n h g) (idle : n≤h) :
    4≤g ∧ g<104 ∧ n≤h ∧ h < 384000^2 := by
  have hh : 0<h := by have := reg.1.1; omega
  have div : n/h ≤ 1 := by
    by_cases eq : n=h
    · simp [eq,Nat.div_self hh]
    · rw [Nat.div_eq_of_lt (by omega)]
      omega
  have bound := reg.2.2.1
  have p : 192000*(n/h+1) ≤ 384000 := by omega
  have gsmall := reg.1.2.2.2.2.2.1
  exact ⟨reg.1.2.1,by omega,idle,bound.trans_le (Nat.pow_le_pow_left p 2)⟩

end Shellsort.JK
