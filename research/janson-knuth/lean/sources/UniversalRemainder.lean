import UniversalSign
import DescendingRemainder

noncomputable section
namespace Shellsort.JK
open Real

private theorem effective_uniform_scale {h k : ℕ} (B : ℝ) (Bp : 0≤B)
    (cap : 3*B+384*B^5*(5+(k:ℝ)) ≤ 2^k) (start : (2^k)^2≤h) :
    3*B+384*B^5*(1+log (4*sqrt h)) ≤ sqrt h := by
  let y := sqrt (h:ℝ)
  let A : ℝ := 2^k
  have ap : 0<A := by dsimp [A]; positivity
  have yA : A≤y := (le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by dsimp [A]; exact_mod_cast start)
  have yp : 0<y := ap.trans_le yA
  have q1 : 1≤y/A := (one_le_div ap).mpr yA
  have ly : log y ≤ (k:ℝ) + y/A := by
    have ld := log_le_sub_one_of_pos (div_pos yp ap)
    rw [log_div yp.ne' ap.ne',show log A=(k:ℝ)*log 2 from log_pow _ _] at ld
    have l2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg k (α:=ℝ))
    linarith only [ld,l2]
  have loge : log (4*y)≤3+(k:ℝ)+y/A := by
    rw [log_mul (by norm_num) yp.ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),ly]
  have prod := mul_le_mul_of_nonneg_right cap (div_nonneg yp.le ap.le)
  change (3*B+384*B^5*(5+(k:ℝ)))*(y/A) ≤ A*(y/A) at prod
  rw [mul_div_cancel₀ _ ap.ne'] at prod
  have v := mul_le_mul_of_nonneg_left q1 (show 0≤3*B+384*B^5*(4+(k:ℝ)) by positivity)
  have u := mul_le_mul_of_nonneg_left loge (show 0≤384*B^5 by positivity)
  change _ ≤ y
  nlinarith only [prod,u,v]

/-- The first gap alone suffices beyond a single effective threshold, with the
second gap and the array length both completely unrestricted in size. -/
theorem all_second_gaps_all_lengths {n h g : ℕ} (hg : 4≤g) (hc : h.Coprime g)
    (start : 2^70≤h) : meanLast n h g ≤ n*psi h g := by
  have hh : 32≤h := by omega
  have room : 8*(17:ℝ)^2 ≤ h := by exact_mod_cast (show 8*17^2≤h by omega)
  exact uniform_logarithmic_sign (by omega) (by omega) hc 17 (by norm_num) room (psi_seventeenth hh hg)
    (effective_uniform_scale (k:=35) 17 (by norm_num) (by norm_num) start)

def UniversalSourceRemainder (n h g : ℕ) : Prop :=
  let B := sourceDenominator h g
  OrderedSourceRemainder n h g ∧ h<2^70 ∧
    ((h:ℝ)<8*B^2 ∨ sqrt h < 3*B+384*B^5*(1+log (4*sqrt h)))

theorem actual_sign_outside_universal_source_remainder {n h g : ℕ} (hn : 0<n) (hh : 0<h)
    (hg : 0<g) (hc : h.Coprime g) (reg : ¬UniversalSourceRemainder n h g) :
    meanLast n h g ≤ n*psi h g := by
  by_cases old : OrderedSourceRemainder n h g
  · have h₁ := old.1.1.1
    have g₁ := old.1.1.2.1
    by_cases box : 2^70≤h
    · exact all_second_gaps_all_lengths g₁ hc box
    let B := sourceDenominator h g
    have floor : 1≤B ∧ (g:ℝ)*sqrt h/B ≤ psi h g := by
      dsimp [B,sourceDenominator]
      split
      · exact ⟨by norm_num,psi_sqrt_lower (by omega) (by omega)⟩
      · split
        · exact ⟨by norm_num,psi_seventeenth (by omega) g₁⟩
        · exact ⟨by norm_num,psi_sixteenth (by omega) (by omega)⟩
    by_cases scale : 8*B^2 ≤ (h:ℝ) ∧ 3*B+384*B^5*(1+log (4*sqrt h)) ≤ sqrt h
    · exact uniform_logarithmic_sign (by omega) (by omega) hc B floor.1 scale.1 floor.2 scale.2
    apply False.elim
    apply reg
    exact ⟨old,by omega,by by_contra! e; exact scale e⟩
  · exact actual_sign_outside_ordered_source_remainder hn hh hg hc old

theorem conjecture_iff_universal_source_remainder : SignedConjecture ↔
    ∀ n h g : ℕ, 0<n → h.Coprime g → UniversalSourceRemainder n h g →
      meanLast n h g ≤ n*psi h g := by
  constructor
  · intro all n h g hn hc reg
    exact all n h g hn (by have := reg.1.1.1.1; omega) (by have := reg.1.1.1.2.1; omega) hc
  · intro pending n h g hn hh hg hc
    by_cases reg : UniversalSourceRemainder n h g
    · exact pending n h g hn hc reg
    · exact actual_sign_outside_universal_source_remainder hn hh hg hc reg

theorem finite_first_gap_remainder {n h g : ℕ} (reg : UniversalSourceRemainder n h g) :
    3≤h ∧ h<2^70 ∧ 4≤g ∧ g<n := ⟨reg.1.1.1.1,reg.2.1,reg.1.1.1.2.1,reg.1.1.1.2.2.1⟩

end Shellsort.JK
