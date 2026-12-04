import IdleSecondAll
import SourceRegions

/-! The exact remaining domain after the source-count, idle-gap and inversion-budget results. -/
noncomputable section
namespace Shellsort.JK

/-- The inequalities are the simultaneous failures of the checked budgets.
In particular both the second gap and the nontrivial shorter gap lie below n. -/
def SourceRemainder (n h g : ℕ) : Prop :=
  3≤h ∧ 4≤g ∧ g<n ∧ g^2<3600*n ∧ g^2*h<100*(n-1)^2 ∧
  (h<n ∨ g<104) ∧
  g^2 < 36*(h-1)^2+9*n*h+2 ∧
  (g<6 ∨ h<32 ∨ g^2*h < 256*(h-1)^2+64*n*h) ∧
  (h<n ∨ g<6 ∨ h<32 ∨ g^2*h < 256*(g-1)^2+64*n*g)

theorem actual_sign_outside_source_remainder {n h g : ℕ} (hn : 0<n) (hh : 0<h)
    (hg : 0<g) (hc : h.Coprime g) (reg : ¬SourceRemainder n h g) :
    meanLast n h g ≤ n*psi h g := by
  by_cases known : ImprovedRegion n h g
  · exact actual_sign_improved_region hn hh hg hc known
  have old := known
  simp only [ImprovedRegion, KernelRegion, not_or, not_and_or,not_le] at old
  by_cases idle : n≤g
  · exact idle_second_all hn hh hg hc idle
  by_cases wide : n≤h ∧ 104≤g
  · exact idle_first_wide wide.1 (by omega) wide.2
  by_cases small : 36*(h-1)^2+9*n*h+2≤g^2
  · exact few_sources_sign (by omega) hg small
  by_cases rms : 6≤g ∧ 32≤h ∧ 256*(h-1)^2+64*n*h≤g^2*h
  · exact first_pass_sign_of_square rms.2.1 rms.1 rms.2.2
  by_cases rmsIdle : n≤h ∧ 6≤g ∧ 32≤h ∧ 256*(g-1)^2+64*n*g≤g^2*h
  · exact first_idle_sign_of_square rmsIdle.1 rmsIdle.2.2.1 rmsIdle.2.1 rmsIdle.2.2.2
  exact False.elim (reg (by unfold SourceRemainder; omega))

theorem conjecture_iff_source_remainder : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → h.Coprime g → SourceRemainder n h g →
      meanLast n h g ≤ n*psi h g := by
  constructor
  · intro all n h g hn hc rest
    exact all n h g hn (by have := rest.1; omega) (by have := rest.2.1; omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : SourceRemainder n h g
    · exact pending n h g hn hc reg
    · exact actual_sign_outside_source_remainder hn hh hg hc reg

end Shellsort.JK
