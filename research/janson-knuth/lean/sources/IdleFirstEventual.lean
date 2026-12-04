import FixedSecondReference
import SourceRegions

noncomputable section
namespace Shellsort.JK
open Filter Real Finset
open scoped Topology BigOperators

theorem fixed_reference_coefficient_strict {g : ℕ} (hg : 4≤g) :
    sqrt g/4 < fixedReferenceCoefficient g := by
  let S := (range g).erase 0
  let u := fun j : ℕ => ((j:ℝ)/g)*(1-(j:ℝ)/g)
  have gp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have low : 3/4 < sqrt (2/π) := by
    apply (lt_sqrt (by norm_num)).mpr
    apply (lt_div_iff₀ pi_pos).mpr
    linarith only [pi_lt_d2]
  have ug (j : ℕ) (hj : j∈S) : 2*u j ≤ sqrt (u j) := by
    have lo : 0≤(j:ℝ)/g := by positivity
    have hi : (j:ℝ)/g≤1 := (div_le_one gp).mpr (by
      exact_mod_cast (mem_range.mp (mem_erase.mp hj).2).le)
    have nz : 0≤u j := mul_nonneg lo (sub_nonneg.mpr hi)
    have up : 0≤1-4*u j := by dsimp [u]; nlinarith [sq_nonneg ((j:ℝ)/g-1/2)]
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [Real.sq_sqrt nz]
    nlinarith only [mul_nonneg nz up]
  have sum := sum_le_sum ug
  have cb : 3/8 * (∑ j ∈ S, sqrt (u j)) ≤ fixedReferenceCoefficient g := by
    change _ ≤ (∑ j ∈ S, sqrt (2/π)*sqrt (u j))/2
    rw [← mul_sum]
    have e := mul_le_mul_of_nonneg_right low.le
      (sum_nonneg (s:=S) (fun j _ => sqrt_nonneg (u j)))
    linarith only [e]
  apply lt_of_lt_of_le _ cb
  by_cases four : g=4
  · subst g
    have se : S = {1,2,3} := by decide
    rw [se]
    norm_num [u, Finset.sum_insert]
    have a : 5/12 < sqrt (3/16) := (lt_sqrt (by norm_num)).mpr (by norm_num)
    have b : sqrt ((1:ℝ)/4) = 1/2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at a b ⊢
    nlinarith only [a,b]
  · have gn : (5:ℝ)≤g := by exact_mod_cast (show 5≤g by omega)
    have sg : sqrt g ≤ ((g:ℝ)+4)/4 := by
      nlinarith only [sq_nonneg (sqrt g-2), Real.sq_sqrt gp.le]
    rw [← mul_sum,show (∑ j ∈ S, u j)=((g:ℝ)^2-1)/(6*g) from
      width_variance_sum g (by omega)] at sum
    have goal₀ : sqrt g/4 < 3/8*(2*(((g:ℝ)^2-1)/(6*g))) := by
      apply lt_of_le_of_lt (div_le_div_of_nonneg_right sg (by norm_num))
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr gn) gp.le,gn]
    exact goal₀.trans_le (mul_le_mul_of_nonneg_left sum (by norm_num))

theorem each_gap_idle_first_eventually {g : ℕ} (hg : 4≤g) :
    ∀ᶠ h : ℕ in atTop, ∀ n, n≤h → meanLast n h g ≤ n*psi h g := by
  have gp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have grow : Tendsto (fun h : ℕ => sqrt (h:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have eps : Tendsto (fun h : ℕ => 2*(g:ℝ)/sqrt h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have physical := (tendsto_const_nhds (x:=sqrt g/4)).add eps
  simp only [add_zero] at physical
  have cmp := physical.eventually_lt (fixed_reference_limit g (by omega)) (fixed_reference_coefficient_strict hg)
  filter_upwards [cmp,eventually_ge_atTop 1] with h bound hh
  intro n idle
  apply (idle_first_f09_bound idle (by omega : 0<g)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  have root : 0<sqrt (h:ℝ) := sqrt_pos.mpr hp
  have phys : (g:ℝ)*sqrt (n/g:ℕ) ≤ sqrt (g:ℝ)*sqrt h := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤((n/g:ℕ):ℝ)),Real.sq_sqrt gp.le,Real.sq_sqrt hp.le]
    have q : ((n/g:ℕ):ℝ)*g ≤ h := by exact_mod_cast (Nat.div_mul_le_self n g).trans idle
    nlinarith only [mul_le_mul_of_nonneg_left q gp.le]
  change sqrt g/4 + 2*(g:ℝ)/sqrt h < psi h g/sqrt h at bound
  have b := (lt_div_iff₀ root).mp bound
  rw [add_mul,div_mul_cancel₀ _ root.ne'] at b
  linarith only [b,phys]

/-- A single length threshold covers every second gap ≥4 for all
arrays on which the first gap is idle. -/
theorem idle_first_uniform_eventual :
    ∃ H : ℕ, ∀ h ≥ H, ∀ n, n≤h → ∀ g, 4≤g → meanLast n h g ≤ n*psi h g := by
  let S := (range 104).filter (fun g => 4≤g)
  have each (g : ℕ) (mem : g∈S) := each_gap_idle_first_eventually (Finset.mem_filter.mp mem).2
  have all := (eventually_all_finset S).mpr each
  obtain ⟨H,bound⟩ := eventually_atTop.mp all
  refine ⟨max H 2, ?_⟩
  intro h hh n idle g hg
  by_cases wide : 104≤g
  · exact idle_first_wide idle (le_trans (le_max_right _ _) hh) wide
  · exact bound h (le_trans (le_max_left _ _) hh) g
      (Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),hg⟩) n idle

end Shellsort.JK
