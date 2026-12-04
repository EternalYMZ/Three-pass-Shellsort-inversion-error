import ActualBands
import GridAudit

/-! The finite compact-endgame tables certify the integral as soon as their
individual signed heights are bounded by the actual reflected threshold costs. -/
noncomputable section
namespace Shellsort.JK.GridEvidence
open Finset MeasureTheory Set Shellsort.JK.Certified Shellsort.JK.Abel

def lengthRatio (n h g : ℕ) : ℝ := ((n/h:ℕ):ℝ)/(g:ℝ)^2

/-- The only input specific to the construction of a physical staircase is its
pointwise lower estimate on its own slab, at thresholds up to one half. All
1,899 interval signs, the 83 table assignments, and their endpoint joins are
computed in Lean. This lemma does not posit the sign of the desired integral. -/
theorem actual_compact_from_cell_heights {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (rows : List GridCover) (member : ((h,g),rows) ∈ assignments)
    (cap : lengthRatio n h g ≤ 4)
    (physical : ∀ c ∈ rows, (c.first:ℝ)/2048 ≤ lengthRatio n h g →
       lengthRatio n h g ≤ (c.finish:ℝ)/2048 →
       ∀ t ∈ Icc (0:ℝ) (1/2),
       stepProfile c.tail Finset.univ (fun i : Fin c.jumps.length => ((c.jumps.get i).1:ℝ)/2048)
         (fun i => ((c.jumps.get i).2:ℝ)) (lengthRatio n h g) t ≤
         (2^22:ℝ)*signedProfile n h g t) : actualCost n h g < n*psi h g := by
  let a := lengthRatio n h g
  have ap : 0 ≤ a := by dsimp [a,lengthRatio]; positivity
  have book := (List.all_eq_true.mp assignments_check) _ member
  have passed := (List.all_eq_true.mp assigned_passes) _ member
  have low : (0:ℝ) ≤ a*2048 := by positivity
  have high : a*2048 ≤ (8192:ℝ) := by dsimp [a]; linarith
  obtain ⟨c,cm,lc,uc⟩ := GridCover.find book (by decide : (0:ℕ)<8192)
    (by exact_mod_cast low) (by exact_mod_cast high)
  have l : (c.first:ℝ)/2048 ≤ a := (div_le_iff₀ (by norm_num : (0:ℝ)<2048)).mpr lc
  have u : a ≤ (c.finish:ℝ)/2048 := (le_div_iff₀ (by norm_num : (0:ℝ)<2048)).mpr uc
  let F := fun t => (2^22:ℝ)*signedProfile n h g t
  have covering : ∀ t ∈ Icc (0:ℝ) 1, stepProfile c.tail Finset.univ
      (fun i : Fin c.jumps.length => ((c.jumps.get i).1:ℝ)/2048)
      (fun i => ((c.jumps.get i).2:ℝ)) a t ≤ F t := by
    intro t ht
    by_cases half : t ≤ 1/2
    · exact physical c cm l u t ⟨ht.1,half⟩
    have inside : 1-t ∈ Icc (0:ℝ) (1/2) := ⟨sub_nonneg.mpr ht.2, by linarith⟩
    simpa only [a,F,stepProfile_reflect,signedProfile_reflect] using physical c cm l u (1-t) inside
  have score := c.integral_pos (S:=2^32) (d:=2048) (by decide) (by decide)
    (List.all_eq_true.mp passed _ cm) l u F
    ((continuous_const.mul (signedProfile_continuous n h g)).intervalIntegrable _ _) covering
  dsimp only [F] at score
  rw [intervalIntegral.integral_const_mul, signedProfile_integral hn hh hg hc] at score
  have divpos := pos_of_mul_pos_right score (by norm_num)
  have positive := (lt_div_iff₀ (show (0:ℝ) < (n:ℝ)*g by positivity)).mp divpos
  linarith

end Shellsort.JK.GridEvidence
end
