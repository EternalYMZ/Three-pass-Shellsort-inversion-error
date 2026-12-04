import CanonicalBlocks
import FairCost
import G3Rotation

noncomputable section
namespace Shellsort.JK.ThreePhase.Grouping

private theorem fair_one_row (l : ℕ) (t : ℝ) (f : Test) (x : ℕ) :
    averageTargets (fun j => full (hit t j) [(l,0)] f) x = fair 1 f x := by
  simp only [averageTargets,Fin.sum_univ_three,full,hit,step,fair,probability_closed]
  norm_num [rot]
  ring

private theorem two_as_external (l₀ l₁ : ℕ) (s₀ s₁ : Fin 3) (t : ℝ) (f : Test) (x : ℕ) :
    averageTargets (fun j => full (hit t j) [(l₀,s₀),(l₁,s₁)] f) x =
      externalTwo t l₀ l₁ s₀ s₁ (f x) (f (x+1)) (f (x+2)) := by
  unfold averageTargets externalTwo
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [full,hit,step,G3.pair]
  ring

private theorem fair_two_exp (f : Test) (x : ℕ) :
    fair 2 f x = G3.pair (1/3) (1/3) (f x) (f (x+1)) (f (x+2)) := by
  simp only [fair,step,G3.pair]
  ring

private theorem equal_external_flip (l : ℕ) (t : ℝ) (f₀ f₁ f₂ : ℝ) :
    externalTwo t l l 0 2 f₀ f₁ f₂ = externalTwo t l l 0 1 f₀ f₁ f₂ := by
  simp only [externalTwo,Fin.sum_univ_three,probability_closed]
  norm_num [rot,G3.pair]
  ring

private theorem true_two_equal_ext (l : ℕ) (t : ℝ) (f : Test)
    (hf : ∀ x, 0 ≤ f x-2*f (x+1)+f (x+2)) (x : ℕ) :
    averageTargets (fun j => full (hit t j) [(l,0),(l,2)] f) x ≤ fair 2 f x := by
  rw [two_as_external,equal_external_flip,fair_two_exp]
  apply sub_nonneg.mp
  rw [two_equal_external]
  have q : 0≤normE (powerE t l) := by unfold normE; positivity
  exact mul_nonneg (by positivity) (hf x)

private theorem true_two_split_ext (l : ℕ) (t : ℝ) (f : Test)
    (hf : ∀ x, 0 ≤ f x-2*f (x+1)+f (x+2)) (x : ℕ) :
    averageTargets (fun j => full (hit t j) [(l+1,0),(l,2)] f) x ≤ fair 2 f x := by
  rw [two_as_external,fair_two_exp]
  apply sub_nonneg.mp
  rw [two_split_external]
  have q : 0≤normE (powerE t l) := by unfold normE; positivity
  exact mul_nonneg (by positivity) (hf x)

private theorem true_four_ext (l : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (f : Test)
    (hf : ∀ x, 0 ≤ f x-2*f (x+1)+f (x+2)) (x : ℕ) :
    averageTargets (fun j => full (hit t j) [(l+1,0),(l+1,1),(l,2),(l,0)] f) x ≤ fair 4 f x := by
  have cmp := real_four_external_le l ht (hf x) (hf (x+1)) (hf (x+2))
  convert cmp using 1
  · unfold averageTargets actualExternalFour
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [full,hit,step,G3.four,G3.pair]
    ring
  · simp only [fair,step,G3.four,G3.pair]
    ring

/-- All six physical residual types can be flattened outside a complete
marked block, for an arbitrary convex continuation. -/
theorem real_residual_external_le (n h : ℕ) (hh : 0<h) (hc : Nat.Coprime h 3)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (f : Test)
    (conv : ∀ x, 0 ≤ f x-2*f (x+1)+f (x+2)) (x : ℕ) :
    averageTargets (fun j => full (hit t j) (residual n h) f) x ≤ fair (residual n h).length f x := by
  have cases := residual_explicit n h hh hc
  dsimp only at cases
  have rs : n%h%3=0 ∨ n%h%3=1 ∨ n%h%3=2 := by omega
  by_cases h₁ : h%3=1
  · simp only [h₁,↓reduceIte] at cases
    rcases rs with h₀|h₁|h₂
    · rw [cases.1 h₀]; exact (fair_one_row _ t f x).le
    · rw [cases.2.1 h₁]; exact (fair_one_row _ t f x).le
    · rw [cases.2.2 h₂]; exact true_four_ext _ ht f conv x
  · simp only [h₁,↓reduceIte] at cases
    rcases rs with h₀|h₁|h₂
    · rw [cases.1 h₀]; exact true_two_equal_ext _ t f conv x
    · rw [cases.2.1 h₁]; exact true_two_split_ext _ t f conv x
    · rw [cases.2.2 h₂]; exact true_two_equal_ext _ t f conv x

end Shellsort.JK.ThreePhase.Grouping
end

#print axioms Shellsort.JK.ThreePhase.Grouping.real_residual_external_le
