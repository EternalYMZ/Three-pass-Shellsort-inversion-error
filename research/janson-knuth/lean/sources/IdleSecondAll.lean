import GlobalReduction
import FewTrialFloors

/-! Charging the first pass closes the entire region in which the second gap is idle. -/
noncomputable section
namespace Shellsort.JK

private theorem charged_first_budget {n h g : ℕ} (hh : 0<h) (hg : 0<g) :
    4*h*meanLast n h g ≤ ((h:ℝ)-1)*n^2 - (n%h:ℕ)*((h:ℝ)-(n%h:ℕ)) := by
  let q := n/h
  let r := n%h
  have total := meanLast_with_paid_passes n h g hh hg
  have nonneg := uniformAverage_mono (fun _ : RankPlacement n => (0:ℝ))
    (fun p => (gapInsertionCost (gapSort p h) g hg : ℝ)) (fun _ => by positivity)
  rw [uniformAverage_const] at nonneg
  have av := (show meanLast n h g + uniformAverage (fun p : RankPlacement n =>
    (gapInsertionCost p h hh : ℝ)) ≤ (n:ℝ)*(n-1:ℝ)/4 by linarith only [total,nonneg])
  rw [uniform_firstPassCost_quotient_remainder n h hh] at av
  change meanLast n h g + ((h:ℝ)*q*((q:ℝ)-1)+2*(r:ℝ)*q)/4 ≤ _ at av
  have rep : (n:ℝ) = h*(q:ℝ)+r := by exact_mod_cast (Nat.div_add_mod n h).symm
  let M := meanLast n h g
  change 4*h*M ≤ ((h:ℝ)-1)*n^2 - (r:ℝ)*((h:ℝ)-r)
  change M + _ ≤ _ at av
  have av' := mul_le_mul_of_nonneg_left av (show 0 ≤ 4*(h:ℝ) by positivity)
  rw [rep] at av' ⊢
  linear_combination (norm := ring_nf) av'
  exact le_rfl

private theorem sign_idle_of_floor {n h g : ℕ} (hn : 0<n) (hh : 2≤h) (hg : 0<g)
    (hc : h.Coprime g) (idle : n≤g)
    (floor : ((h:ℝ)-1)*((g:ℝ)^2-1)/(4*h*g) ≤ psi h g) : meanLast n h g ≤ n*psi h g := by
  have hr : (1:ℝ) ≤ h := by exact_mod_cast (show 1≤h by omega)
  have gr : (1:ℝ) ≤ g := by exact_mod_cast hg
  have gp : 0<(g:ℝ) := by positivity
  have av := charged_first_budget (h:=h) (g:=g) (n:=n) (by omega) hg
  let r := n%h
  have rr : (r:ℝ) < h := by exact_mod_cast Nat.mod_lt n (show 0<h by omega)
  have paid : (4*(h:ℝ)*meanLast n h g)*g ≤ (h-1:ℝ)*n*(g^2-1) := by
    have times := mul_le_mul_of_nonneg_right av gp.le
    change _ ≤ (((h:ℝ)-1)*n^2-(r:ℝ)*(h-r))*g at times
    rcases lt_or_eq_of_le idle with lt|eq
    · have ns : (n:ℝ)+1≤g := by exact_mod_cast (Nat.succ_le_of_lt lt)
      have sg := mul_le_mul_of_nonneg_right ns gp.le
      have save : (n:ℝ)*g ≤ (g:ℝ)^2-1 := by nlinarith only [sg,gr]
      have compare := mul_le_mul_of_nonneg_left save
        (show 0≤((h:ℝ)-1)*n by positivity)
      have neg := mul_nonneg (mul_nonneg (Nat.cast_nonneg r (α:=ℝ)) (sub_nonneg.mpr rr.le)) gp.le
      nlinarith only [times,compare,neg]
    · have nz : 0<r := by
        by_contra! no
        have rd : h ∣ g := eq ▸ Nat.dvd_of_mod_eq_zero (show n%h=0 by omega)
        have one : h=1 := Nat.eq_one_of_dvd_coprimes hc (dvd_refl h) rd
        omega
      have r1 : (1:ℝ)≤r := by exact_mod_cast nz
      have r2 : (r:ℝ)+1≤h := by exact_mod_cast (Nat.mod_lt n (show 0<h by omega))
      have s := mul_nonneg (sub_nonneg.mpr r1) (show 0≤(h:ℝ)-(r:ℝ)-1 by linarith)
      have gtcomp := mul_le_mul_of_nonneg_right (show (h:ℝ)-1 ≤ (r:ℝ)*(h-r) by nlinarith only [s]) gp.le
      rw [show (n:ℝ)=g by exact_mod_cast eq] at times ⊢
      nlinarith only [times,gtcomp]
  apply le_trans _ (mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg n))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (show (0:ℝ)<4*h*g by positivity)).mpr
  nlinarith only [paid]

theorem idle_second_all {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (idle : n≤g) : meanLast n h g ≤ n*psi h g := by
  by_cases small : h≤2
  · exact actual_sign_in_region hh hg hc (Or.inl small)
  apply sign_idle_of_floor hn (by omega) hg hc idle
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  by_cases three : h=3
  · subst h
    apply le_trans _ (psi_two_trial_floor (by decide : 3≤3) hg)
    push_cast
    field_simp
    nlinarith only
  by_cases four : h=4
  · subst h
    apply le_trans _ (psi_four_source_floor (by decide : 4≤4) hg)
    push_cast
    field_simp
    nlinarith only
  apply le_trans _ (psi_five_source_floor (show 5≤h by omega) hg)
  have gg : 0≤(g:ℝ)^2-1 := by nlinarith [show (1:ℝ)≤g by exact_mod_cast hg, sq_nonneg ((g:ℝ)-1)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ gp).mpr
  nlinarith only [mul_nonneg gg gp.le]

end Shellsort.JK
