import IdleGaps

/-! Second-moment cost bounds after one active pass, for both orders of the idle gap. -/
noncomputable section
namespace Shellsort.JK
open scoped BigOperators

/-- Keep the squared conditional drift and variance together up to Cauchy--Schwarz. -/
theorem single_pass_rms (n k : ℕ) (hk : 0<k) :
    uniformAverage (fun p : RankPlacement n => footrule (gapSort p k)) ≤
      n * Real.sqrt (((k:ℝ)-1)^2+(n:ℝ)*k/4) := by
  rw [uniform_onePass_footrule_by_original_positions]
  let R := Real.sqrt (((k:ℝ)-1)^2+(n:ℝ)*k/4)
  have key (i : Fin n) :
      uniformAverage (fun p : RankPlacement n =>
        |((gapSort p k (p.symm i)).val : ℝ)-((p.symm i).val : ℝ)|) ≤ R := by
    simp_rw [actual_onePass_tag_displacement _ k hk i]
    apply uniform_tagged_mean_le_of_full_bernoulli_bound i
      (fun B => |firstPassSubsetDisplacement k i B.val|)
    intro t ht0 ht1
    change mean (bernoulliVectorWeight t n)
      (fun z => |firstPassSubsetDisplacement k i (fullBitsSubset i z)|) ≤ R
    simp_rw [fullBits_onePass_displacement]
    let Z := firstPassBitDisplacement k i
    let w := bernoulliVectorWeight t n
    have dr := firstPassBitDisplacement_mean_bound k hk i t ⟨ht0,ht1⟩
    have var := firstPassBitDisplacement_variance_bound k hk i t
    have drsq := mul_self_le_mul_self (abs_nonneg _) dr
    have id := centeredSecond_identity w Z (bernoulliVectorWeight_sum t n)
    have rhs : R^2 = ((k:ℝ)-1)^2+(n:ℝ)*k/4 := Real.sq_sqrt (by positivity)
    apply absMean_le_of_second _ _ (bernoulliVectorWeight_nonneg _ ⟨ht0,ht1⟩ n)
      (bernoulliVectorWeight_sum _ _)
    · exact Real.sqrt_nonneg _
    · dsimp only [Z,w] at id
      nlinarith [sq_abs (mean (bernoulliVectorWeight t n) (firstPassBitDisplacement k i))]
  exact (Finset.sum_le_sum (fun i _ => key i)).trans_eq (by simp [R])

/-- When the first gap is idle, all dependence of the physical cost on h disappears. -/
theorem first_idle_last_rms {n h g : ℕ} (idle : n≤h) (hg : 0<g) :
    meanLast n h g ≤ n * Real.sqrt (((g:ℝ)-1)^2+(n:ℝ)*g/4) := by
  unfold meanLast
  simp_rw [gapSort_idle idle]
  exact (uniformAverage_mono _ _ (fun p : RankPlacement n =>
    ordinaryInsertionCost_le_footrule (gapSort p g))).trans (single_pass_rms n g hg)

/-- This also applies if a later pass does useful work, by footrule contraction. -/
theorem first_active_last_rms (n h g : ℕ) (hh : 0<h) :
    meanLast n h g ≤ n * Real.sqrt (((h:ℝ)-1)^2+(n:ℝ)*h/4) :=
  (uniformAverage_mono _ _ (fun p : RankPlacement n =>
    (ordinaryInsertionCost_le_footrule _).trans (gapSort_footrule_le (gapSort p h) g))).trans
    (single_pass_rms n h hh)

theorem psi_sixteenth {h g : ℕ} (hh : 32≤h) (hg : 6≤g) :
    (g:ℝ)*Real.sqrt h / 16 ≤ psi h g := by
  let s := Real.sqrt (1+3*((h:ℝ)-1)/2)
  have hr : (32:ℝ) ≤ h := by exact_mod_cast hh
  have gr : (6:ℝ) ≤ g := by exact_mod_cast hg
  have s0 : 0<s := Real.sqrt_pos.2 (by linarith)
  have sr : s^2=1+3*((h:ℝ)-1)/2 := Real.sq_sqrt (by linarith)
  have sh := Real.sq_sqrt (show (0:ℝ) ≤ h by positivity)
  have sl : s ≤ 5*Real.sqrt h/4 := (sq_le_sq₀ s0.le (by positivity)).mp (by nlinarith)
  have h₁ : 31*(h:ℝ)/32 ≤ h-1 := by linarith
  have g₁ : 31*(g:ℝ)^2/32 ≤ (g:ℝ)^2-1 := by nlinarith [sq_nonneg ((g:ℝ)-6)]
  have prod := mul_le_mul h₁ g₁ (by positivity) (by linarith : 0 ≤ (h:ℝ)-1)
  have core := psi_variance_lower (show 2≤h by omega) (show 2≤g by omega)
  change _ ≤ s * psi h g at core
  apply le_of_mul_le_mul_left (a:=s) _ s0
  calc
    s*(g*Real.sqrt h/16) ≤ (5*Real.sqrt h/4)*(g*Real.sqrt h/16) :=
      mul_le_mul_of_nonneg_right sl (by positivity)
    _ = 5*(h:ℝ)*g/64 := by nlinarith only [congrArg (fun x : ℝ => x*g) sh]
    _ ≤ ((h:ℝ)-1)*((g:ℝ)^2-1)/(12*g) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [prod, mul_nonneg (Nat.cast_nonneg h (α:=ℝ)) (sq_nonneg (g:ℝ))]
    _ ≤ _ := core

private theorem rms_to_sign {n h g k : ℕ} (b : meanLast n h g ≤
      n*Real.sqrt (((k:ℝ)-1)^2+(n:ℝ)*k/4)) (hk : 1≤k)
    (low : (g:ℝ)*Real.sqrt h/16 ≤ psi h g)
    (test : 256*(k-1)^2+64*n*k≤g^2*h) : meanLast n h g ≤ n*psi h g := by
  have casts : 256*((k:ℝ)-1)^2+64*n*k≤(g:ℝ)^2*h := by
    have t : (256:ℝ)*((k-1:ℕ):ℝ)^2+64*n*k≤(g:ℝ)^2*h := by exact_mod_cast test
    simpa [Nat.cast_sub hk] using t
  have sh := Real.sq_sqrt (show (0:ℝ) ≤ h by positivity)
  have ss := Real.sq_sqrt (show 0≤((k:ℝ)-1)^2+(n:ℝ)*k/4 by positivity)
  have rhs : Real.sqrt (((k:ℝ)-1)^2+(n:ℝ)*k/4) ≤ g*Real.sqrt h/16 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [ss,casts,congrArg (fun x : ℝ => (g:ℝ)^2*x) sh]
  exact b.trans (mul_le_mul_of_nonneg_left (rhs.trans low) (Nat.cast_nonneg _))

theorem first_idle_sign_of_square {n h g : ℕ} (idle : n≤h) (hh : 32≤h) (hg : 6≤g)
    (test : 256*(g-1)^2+64*n*g≤g^2*h) : meanLast n h g ≤ n*psi h g :=
  rms_to_sign (first_idle_last_rms idle (by omega)) (by omega) (psi_sixteenth hh hg) test

theorem first_pass_sign_of_square {n h g : ℕ} (hh : 32≤h) (hg : 6≤g)
    (test : 256*(h-1)^2+64*n*h≤g^2*h) : meanLast n h g ≤ n*psi h g :=
  rms_to_sign (first_active_last_rms n h g (by omega)) (by omega) (psi_sixteenth hh hg) test

end Shellsort.JK
