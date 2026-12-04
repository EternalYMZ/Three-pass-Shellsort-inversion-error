import BlockSign

noncomputable section
namespace Shellsort.JK
open Real

private theorem effective_descending_scale {h g k : ℕ} (hg : 0<g) (desc : g≤h) (B : ℝ)
    (Bp : 0≤B) (cap : 3*B+384*B^5*(4+3*(k:ℝ)) ≤ 2^k)
    (start : (2^k)^2≤h) :
    3*B+384*B^5*(1+log ((g:ℝ)*sqrt (sqrt h))) ≤ sqrt h := by
  let y := sqrt (h:ℝ)
  let A : ℝ := 2^k
  have ap : 0<A := by dsimp [A]; positivity
  have yA : A≤y := (le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by dsimp [A]; exact_mod_cast start)
  have y1 : 1≤y := (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)).trans yA
  have yp : 0<y := by linarith
  have q1 : 1≤y/A := (one_le_div ap).mpr yA
  have ly : log y ≤ (k:ℝ) + y/A := by
    have ld := log_le_sub_one_of_pos (div_pos yp ap)
    rw [log_div yp.ne' ap.ne',show log A=(k:ℝ)*log 2 from log_pow _ _] at ld
    have l2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg k (α:=ℝ))
    linarith only [ld,l2]
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have yr : sqrt y ≤ y := by
    apply (sqrt_le_iff).mpr ⟨yp.le,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left y1 yp.le]
  have gsmall : (g:ℝ)≤y^2 := by
    rw [show y^2=(h:ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast desc
  have loge : log ((g:ℝ)*sqrt y)≤3*log y := by
    rw [← show log (y^3)=3*log y by rw [log_pow]; norm_num]
    apply log_le_log (mul_pos gp (sqrt_pos.mpr yp))
    have e := mul_le_mul gsmall yr (sqrt_nonneg _) (sq_nonneg y)
    nlinarith only [e]
  have prod := mul_le_mul_of_nonneg_right cap (div_nonneg yp.le ap.le)
  change (3*B+384*B^5*(4+3*(k:ℝ)))*(y/A) ≤ A*(y/A) at prod
  rw [mul_div_cancel₀ _ ap.ne'] at prod
  have v := mul_le_mul_of_nonneg_left q1 (show 0≤3*B+384*B^5*(1+3*(k:ℝ)) by positivity)
  have u := mul_le_mul_of_nonneg_left (show log ((g:ℝ)*sqrt y) ≤ 3*((k:ℝ)+y/A) by linarith only [loge,ly])
    (show 0≤384*B^5 by positivity)
  change _ ≤ y
  nlinarith only [prod,u,v]

/-- All decreasing coprime gap pairs above a single effective first-gap
threshold satisfy the conjecture simultaneously for every array length. -/
theorem descending_all_length {n h g : ℕ} (hg : 2≤g) (desc : g≤h) (hc : h.Coprime g)
    (start : 2^86≤h) : meanLast n h g ≤ n*psi h g := by
  have hh := hg.trans desc
  apply descending_logarithmic_sign hh hg desc hc 40 (by norm_num) (psi_sqrt_lower hh hg)
  apply effective_descending_scale (k:=43) (by omega) desc _ (by norm_num) (by norm_num)
  exact start

theorem descending_all_length_six {n h g : ℕ} (hg : 6≤g) (desc : g≤h) (hc : h.Coprime g)
    (start : 2^72≤h) : meanLast n h g ≤ n*psi h g := by
  have hh : 32≤h := by omega
  apply descending_logarithmic_sign (by omega) (by omega) desc hc 16 (by norm_num) (psi_sixteenth hh hg)
  apply effective_descending_scale (k:=36) (by omega) desc _ (by norm_num) (by norm_num)
  exact start

theorem psi_seventeenth {h g : ℕ} (hh : 32≤h) (hg : 4≤g) :
    (g:ℝ)*sqrt h/17 ≤ psi h g := by
  let a := sqrt (1+3*((h:ℝ)-1)/2)
  have hp : (32:ℝ)≤h := by exact_mod_cast hh
  have gp : (4:ℝ)≤g := by exact_mod_cast hg
  have ha : 0<a := sqrt_pos.mpr (by linarith)
  have asq : a^2=1+3*((h:ℝ)-1)/2 := Real.sq_sqrt (by linarith)
  have hs := Real.sq_sqrt (Nat.cast_nonneg h (α:=ℝ))
  have small : a ≤ 5*sqrt h/4 := (sq_le_sq₀ ha.le (by positivity)).mp (by nlinarith only [asq,hs])
  have h₁ : 31*(h:ℝ)/32 ≤ h-1 := by linarith
  have g₁ : 15*(g:ℝ)^2/16 ≤ (g:ℝ)^2-1 := by nlinarith [sq_nonneg ((g:ℝ)-4)]
  have prod := mul_le_mul h₁ g₁ (by positivity) (by linarith : 0≤(h:ℝ)-1)
  have core := psi_variance_lower (show 2≤h by omega) (show 2≤g by omega)
  change _ ≤ a*psi h g at core
  apply le_of_mul_le_mul_left (a:=a) _ ha
  calc a*(g*sqrt h/17) ≤ (5*sqrt h/4)*(g*sqrt h/17) := mul_le_mul_of_nonneg_right small (by positivity)
       _ = 5*(h:ℝ)*g/68 := by nlinarith only [congrArg (fun z : ℝ => (g:ℝ)*z) hs]
       _ ≤ ((h:ℝ)-1)*((g:ℝ)^2-1)/(12*g) := by
         apply (le_div_iff₀ (by positivity)).mpr
         nlinarith only [prod,mul_nonneg (Nat.cast_nonneg h (α:=ℝ)) (sq_nonneg (g:ℝ))]
       _ ≤ _ := core

theorem descending_all_length_four {n h g : ℕ} (hg : 4≤g) (desc : g≤h) (hc : h.Coprime g)
    (start : 2^72≤h) : meanLast n h g ≤ n*psi h g := by
  have hh : 32≤h := by omega
  apply descending_logarithmic_sign (by omega) (by omega) desc hc 17 (by norm_num) (psi_seventeenth hh hg)
  apply effective_descending_scale (k:=36) (by omega) desc _ (by norm_num) (by norm_num)
  exact start

end Shellsort.JK
