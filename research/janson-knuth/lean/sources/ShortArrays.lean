import JKSign.Physical
import Shellsort.FirstPassUpper
import Shellsort.GapMonotone

/-! A uniform certificate-free region for the signed Janson–Knuth bound. -/
noncomputable section
namespace Shellsort.JK
open scoped BigOperators

private theorem sums_one_two (g : ℕ) :
    (∑ j ∈ Finset.range g, (j : ℝ)) = g * (g-1 : ℝ)/2 ∧
    (∑ j ∈ Finset.range g, (j : ℝ)^2) = g * (g-1 : ℝ) * (2*g-1)/6 := by
  induction g with
  | zero => norm_num
  | succ g ih =>
    simp only [Finset.sum_range_succ, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

/-- Sum of the variances of one Bernoulli trial over the actual discrete arc widths. -/
theorem width_variance_sum (g : ℕ) (hg : 0 < g) :
    ∑ j ∈ (Finset.range g).erase 0, ((j : ℝ)/g)*(1-(j : ℝ)/g) =
      ((g : ℝ)^2-1)/(6*g) := by
  have gn : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have er := Finset.sum_erase_add (Finset.range g)
    (fun j : ℕ => ((j : ℝ)/g)*(1-(j : ℝ)/g)) (Finset.mem_range.mpr hg)
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, add_zero] at er
  rw [er]
  simp_rw [show ∀ j : ℕ, ((j:ℝ)/g)*(1-(j:ℝ)/g) = (j:ℝ)/g-(j:ℝ)^2/g^2
    from fun _ => by ring]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      (sums_one_two g).1, (sums_one_two g).2]
  field_simp
  ring

/-- An integrated lower bound on the exact binomial reference; the center may be off the mean. -/
theorem psi_variance_lower {h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g) :
    ((h:ℝ)-1)*((g:ℝ)^2-1)/(12*g) ≤
      Real.sqrt (1+3*((h:ℝ)-1)/2) * psi h g := by
  let N : ℝ := (h:ℝ)-1
  let s := Real.sqrt (1+3*N/2)
  have hR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have gR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have nnon : 0 ≤ N := by dsimp [N]; linarith
  have nc : ((h-1 : ℕ):ℝ) = N := by dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ h)]; norm_num
  have each (j : ℕ) (hj : j ∈ (Finset.range g).erase 0) :
      N * (((j:ℝ)/g)*(1-(j:ℝ)/g)) ≤ s * referenceArc h g j := by
    let p : ℝ := j/g
    let v := N*(p*(1-p))
    have gp : 0 < (g:ℝ) := by linarith
    have q0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) gp.le
    have q1 : p ≤ 1 := (div_le_one gp).mpr (by
      exact_mod_cast (Finset.mem_range.mp (Finset.mem_erase.mp hj).2).le)
    have v0 : 0 ≤ v := mul_nonneg nnon (mul_nonneg q0 (sub_nonneg.mpr q1))
    have vu : v ≤ N/4 := by
      dsimp [v]
      have hm := mul_le_mul_of_nonneg_left
        (show p*(1-p) ≤ 1/4 by nlinarith [sq_nonneg (p-1/2)]) nnon
      linarith
    have mp := poissonBinomial_abs_lower (fun _ : Fin (h-1) => p)
      (fun _ => ⟨q0,q1⟩) (((h*j/g:ℕ):ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nc] at mp
    change v / Real.sqrt (1+6*v) ≤ referenceArc h g j at mp
    have sp : 0 < Real.sqrt (1+6*v) := Real.sqrt_pos.2 (by linarith)
    have sl : Real.sqrt (1+6*v) ≤ s := Real.sqrt_le_sqrt (by linarith)
    have rn : 0 ≤ referenceArc h g j := (div_nonneg v0 sp.le).trans mp
    change v ≤ s * referenceArc h g j
    calc
      v ≤ referenceArc h g j * Real.sqrt (1+6*v) := (div_le_iff₀ sp).mp mp
      _ ≤ referenceArc h g j * s := mul_le_mul_of_nonneg_left sl rn
      _ = _ := mul_comm _ _
  have sum := Finset.sum_le_sum each
  rw [← Finset.mul_sum, ← Finset.mul_sum, width_variance_sum g (by omega)] at sum
  unfold psi
  change N * ((g:ℝ)^2-1)/(12*g) ≤ s * (_/2)
  rw [show N*((g:ℝ)^2-1)/(12*g) = N*(((g:ℝ)^2-1)/(6*g))/2 from by ring]
  linarith

/-- A convenient numerical consequence of the exact variance sum. -/
theorem psi_sqrt_lower {h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g) :
    (g:ℝ)*Real.sqrt h / 40 ≤ psi h g := by
  have hR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have gR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have gp : 0 < (g:ℝ) := by linarith
  have hp : 0 < (h:ℝ) := by linarith
  let s := Real.sqrt (1+3*((h:ℝ)-1)/2)
  have sp : 0 < s := Real.sqrt_pos.2 (by linarith)
  have sqh := Real.sq_sqrt hp.le
  have sqs := Real.sq_sqrt (show 0 ≤ 1+3*((h:ℝ)-1)/2 by linarith)
  have hq := Real.sqrt_nonneg (h:ℝ)
  have upper : s ≤ 5*Real.sqrt h/4 := by
    dsimp [s]
    nlinarith [sq_nonneg (Real.sqrt h), sq_nonneg
      (Real.sqrt (1+3*((h:ℝ)-1)/2)-5*Real.sqrt h/4),
      Real.sqrt_nonneg (1+3*((h:ℝ)-1)/2)]
  have gs : 3*(g:ℝ)^2/4 ≤ (g:ℝ)^2-1 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) gR]
  have prod := mul_le_mul (show (h:ℝ)/2 ≤ (h:ℝ)-1 by linarith) gs
    (by positivity : (0:ℝ) ≤ 3*(g:ℝ)^2/4) (by linarith)
  have mid : (h:ℝ)*g/32 ≤ ((h:ℝ)-1)*((g:ℝ)^2-1)/(12*g) :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 12*g)).mpr (by nlinarith only [prod])
  have low := mid.trans (psi_variance_lower hh hg)
  apply (le_of_mul_le_mul_left (a := s) _ sp)
  calc
    s*((g:ℝ)*Real.sqrt h/40) ≤ (5*Real.sqrt h/4)*((g:ℝ)*Real.sqrt h/40) :=
      mul_le_mul_of_nonneg_right upper (by positivity)
    _ = (h:ℝ)*g/32 := by rw [show (5*Real.sqrt (h:ℝ)/4)*(g*Real.sqrt h/40) =
      Real.sqrt h^2*g/32 from by ring, sqh]
    _ ≤ _ := low

abbrev meanLast (n h g : ℕ) : ℝ :=
  uniformAverage (fun p : RankPlacement n =>
    (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide) : ℝ))

/-- Either stop at the first-pass footrule, or use the absolute diameter of all positions. -/
theorem meanLast_le_min (n h g : ℕ) (hh : 0 < h) :
    meanLast n h g ≤ n * min (n:ℝ) ((h:ℝ)-1+Real.sqrt ((n:ℝ)*h)/2) := by
  have step (p : RankPlacement n) :
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ) ≤ footrule (gapSort p h) :=
    (ordinaryInsertionCost_le_footrule _).trans (gapSort_footrule_le _ _)
  have full := (uniformAverage_mono _ _ step).trans (uniform_onePass_footrule_bound n h hh)
  have diam (p : RankPlacement n) : footrule p ≤ (n:ℝ)*n := by
    unfold footrule transport
    calc
      _ ≤ ∑ _x : Fin n, (n:ℝ) := Finset.sum_le_sum fun x _ => by
        have h1 : ((p x).val:ℝ) ≤ n := by exact_mod_cast (p x).isLt.le
        have h2 : (x.val:ℝ) ≤ n := by exact_mod_cast x.isLt.le
        simp only [Equiv.refl_apply]
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (p x).val (α:=ℝ)],
          by linarith [Nat.cast_nonneg x.val (α:=ℝ)]⟩
      _ = _ := by simp
  have rough := uniformAverage_mono _ _ (fun p : RankPlacement n => (step p).trans (diam _))
  rw [uniformAverage_const] at rough
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  exact le_min rough full

/-- No finite table or analytic hypothesis: all array lengths with 3600*n ≤ g²,
including both gap orders. Coprimality is unnecessary in this region. -/
theorem lastCost_le_psi_short {n h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g)
    (size : 3600*n ≤ g^2) : meanLast n h g ≤ n * psi h g := by
  have gR : (0:ℝ) ≤ g := by positivity
  have nR : (0:ℝ) ≤ n := by positivity
  have hR : (0:ℝ) ≤ h := by positivity
  have n2 := Real.sq_sqrt nR
  have h2 := Real.sq_sqrt hR
  have qn := Real.sqrt_nonneg (n:ℝ)
  have qh := Real.sqrt_nonneg (h:ℝ)
  have sz : (3600:ℝ)*n ≤ (g:ℝ)^2 := by exact_mod_cast size
  have sg : 60*Real.sqrt n ≤ (g:ℝ) := by nlinarith
  have joint : Real.sqrt ((n:ℝ)*h) = Real.sqrt n * Real.sqrt h := Real.sqrt_mul nR _
  apply (meanLast_le_min n h g (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ nR
  apply le_trans _ (psi_sqrt_lower hh hg)
  have prod := mul_le_mul_of_nonneg_right sg qh
  by_cases hn : h ≤ n
  · apply (min_le_right _ _).trans
    have sn := Real.sqrt_le_sqrt (show (h:ℝ) ≤ n by exact_mod_cast hn)
    rw [joint]
    nlinarith only [prod, h2, mul_le_mul_of_nonneg_right sn qh]
  · apply (min_le_left _ _).trans
    have sn := Real.sqrt_le_sqrt (show (n:ℝ) ≤ h by exact_mod_cast (le_of_not_ge hn))
    nlinarith only [prod, n2, mul_le_mul_of_nonneg_left sn qn, nR]

/-- A second unbounded region, including a first gap larger than the array. -/
theorem lastCost_le_psi_large_first {n h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g)
    (size : 1600*n^2 ≤ g^2*h) : meanLast n h g ≤ n * psi h g := by
  have castSize : (1600:ℝ)*(n:ℝ)^2 ≤ (g:ℝ)^2*h := by exact_mod_cast size
  have hs := Real.sq_sqrt (Nat.cast_nonneg h (α:=ℝ))
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have productNonneg : 0 ≤ (g:ℝ)*Real.sqrt h := by positivity
  have square : (40*(n:ℝ))^2 ≤ ((g:ℝ)*Real.sqrt h)^2 := by
    rw [mul_pow, mul_pow, hs]
    norm_num
    exact castSize
  have compare := (sq_le_sq₀ (by positivity : 0 ≤ 40*(n:ℝ)) productNonneg).mp square
  exact (meanLast_le_min n h g (by omega)).trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans ((show (n:ℝ) ≤ g*Real.sqrt h/40 by linarith).trans
      (psi_sqrt_lower hh hg))) hn)

/-- A finite scalar criterion which retains the exact width sum and the better
of the first-pass bound and the diameter. -/
theorem lastCost_le_psi_of_variance_test {n h g : ℕ} (hh : 2 ≤ h) (hg : 2 ≤ g)
    (test : Real.sqrt (1+3*((h:ℝ)-1)/2) *
        min (n:ℝ) ((h:ℝ)-1+Real.sqrt ((n:ℝ)*h)/2) ≤ ((h:ℝ)-1)*((g:ℝ)^2-1)/(12*g)) :
    meanLast n h g ≤ n * psi h g := by
  have hR : (2:ℝ) ≤ h := by exact_mod_cast hh
  have pos : 0 < Real.sqrt (1+3*((h:ℝ)-1)/2) := Real.sqrt_pos.2 (by linarith)
  exact (meanLast_le_min n h g (by omega)).trans (mul_le_mul_of_nonneg_left
    (le_of_mul_le_mul_left (test.trans (psi_variance_lower hh hg)) pos) (Nat.cast_nonneg _))

/-- A unit gap leaves zero actual terminal work and zero reference. -/
theorem unit_gap_equality {n h g : ℕ} (unit : h = 1 ∨ g = 1) :
    meanLast n h g = n * psi h g := by
  have zcost : (gapInsertionCost (Equiv.refl (Fin n)) 1 (by decide):ℝ) = 0 := by
    have bound := ordinaryInsertionCost_le_footrule (Equiv.refl (Fin n))
    simp only [footrule, transport, Equiv.refl_apply, sub_self, abs_zero, Finset.sum_const_zero] at bound
    exact le_antisymm bound (by positivity)
  have fixed : gapSort (Equiv.refl (Fin n)) g = Equiv.refl _ :=
    gapSort_unique _ _ _ (fun _ => rfl) (fun _ _ _ => Iff.rfl)
  rcases unit with rfl | rfl
  · have zpsi : psi 1 g = 0 := by
      unfold psi
      have each (j : ℕ) (hj : j ∈ (Finset.range g).erase 0) : referenceArc 1 g j = 0 := by
        have hjg := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        rw [referenceArc_eq_binomial_sum]
        simp [Nat.div_eq_of_lt hjg]
      rw [Finset.sum_eq_zero each]
      norm_num
    simp only [meanLast, gapSort_one, fixed, zcost, uniformAverage_const, zpsi, mul_zero]
  · have zpsi : psi h 1 = 0 := by simp [psi]
    simp only [meanLast, gapSort_one, zcost, uniformAverage_const, zpsi, mul_zero]

end Shellsort.JK
end
