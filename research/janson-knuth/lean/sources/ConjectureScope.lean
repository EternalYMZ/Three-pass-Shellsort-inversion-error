import IdleGaps
import OddTerminal
import TwoFirstFinal

/-! Unconditional regions and the precise complement for the universal signed claim. -/
namespace Shellsort.JK

def KernelRegion (n h g : ℕ) : Prop :=
  h ≤ 2 ∨ g ≤ 2 ∨ n ≤ min h g ∨ 3600*n ≤ g^2 ∨ 1600*n^2 ≤ g^2*h

theorem actual_sign_in_region {n h g : ℕ} (hh : 0<h) (hg : 0<g) (hc : h.Coprime g)
    (region : KernelRegion n h g) : meanLast n h g ≤ n*psi h g := by
  by_cases one : h=1 ∨ g=1
  · exact (unit_gap_equality one).le
  have h2 : 2 ≤ h := by omega
  have g2 : 2 ≤ g := by omega
  rcases region with small | small | idle | short | large
  · have val : h = 2 := by omega
    subst h
    exact Certified.TwoFirst.true_cost_first_two n g hc
  · have val : g = 2 := by omega
    subst g
    exact Certified.Parity.lastCost_second_gap_two n h hc
  · exact lastCost_le_psi_idle h2 g2 idle
  · exact lastCost_le_psi_short h2 g2 short
  · exact lastCost_le_psi_large_first h2 g2 large

def SignedConjecture : Prop :=
  ∀ n h g : ℕ, 0<n → 0<h → 0<g → h.Coprime g → meanLast n h g ≤ n*psi h g

/-- Logical reduction. Its right side is the remaining proof obligation. -/
theorem conjecture_iff_remaining : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → 3≤h → 3≤g → h.Coprime g → min h g<n →
      g^2<3600*n → g^2*h<1600*n^2 → meanLast n h g ≤ n*psi h g := by
  constructor
  · intro full n h g hn hh hg hc _ _ _
    exact full n h g hn (by omega) (by omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : KernelRegion n h g
    · exact actual_sign_in_region hh hg hc reg
    simp only [KernelRegion,not_or,not_le] at reg
    exact pending n h g hn (by omega) (by omega) hc reg.2.2.1 reg.2.2.2.1 reg.2.2.2.2

end Shellsort.JK
