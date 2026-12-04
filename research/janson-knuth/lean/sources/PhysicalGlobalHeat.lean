import PhysicalRationalBudget
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Real ZMod Shellsort.JK.Mode
open scoped BigOperators
variable {g : ℕ} [NeZero g]

private def shell : ℕ → ℝ
  | 0 => 0
  | 1 => 1/125
  | j+2 => (1/2401)^(j+1)

private theorem shell_nonneg (j : ℕ) : 0≤shell j := by
  rcases j with _|_ |j <;> simp [shell]

private theorem shell_sum (n : ℕ) : ∑ j ∈ range n, shell j ≤ 1/125+1/2400 := by
  have geom (m : ℕ) : 2400*(∑ j ∈ range m, (1/2401:ℝ)^(j+1))+(1/2401:ℝ)^m=1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,pow_succ _ m]
      linarith only [ih]
  rcases n with _|n
  · norm_num
  rcases n with _|n
  · norm_num [shell]
  rw [sum_range_succ',sum_range_succ']
  change (∑ j ∈ range n, (1/2401:ℝ)^(j+1))+1/125+0≤1/125+1/2400
  linarith only [geom n, pow_nonneg (by norm_num : (0:ℝ)≤1/2401) n]

private theorem exp_neg8 : Real.exp (-8) ≤ 1/2401 := by
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (show (27:ℝ)/10 ≤exp 1 by linarith [Real.exp_one_gt_d9]) 8
  rw [←Real.exp_nat_mul] at e
  norm_num at e
  linarith only [e]

private theorem small_half (hg : 25≤g) (u : ZMod g) (hu : u≠0) (half : 2*u.val≤g) :
    exp (-((g:ℝ)^2/4)*attenuation u) ≤ shell u.val := by
  have gp : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have pos : u.val≠0 := (ZMod.val_eq_zero u).not.mpr hu
  by_cases first : u.val=1
  · have peak := heatPeak hg 1 (show Nat.Coprime 1 g by simp) u hu
    simpa [heatWeight,first,shell] using peak
  have j : 2≤u.val := by omega
  have k : ((u.val-1:ℕ):ℝ)=(u.val:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have d := show (2:ℝ)*(u.val:ℝ)≤g by exact_mod_cast half
  have piG : 0<π/(g:ℝ) := by positivity
  have hx : π/(g:ℝ)*(u.val:ℝ)≤π/2 := by
    have t := mul_le_mul_of_nonneg_left d piG.le
    have eq : π/(g:ℝ)*g=π := div_mul_cancel₀ _ gp.ne'
    rw [eq] at t
    linarith
  have jordan := mul_le_sin (by positivity : 0≤π/(g:ℝ)*(u.val:ℝ)) hx
  have lo := mul_le_mul_of_nonneg_left jordan gp.le
  have eq : (g:ℝ)*(2/π*(π/g*(u.val:ℝ)))=2*(u.val:ℝ) := by field_simp
  rw [eq] at lo
  have sq := pow_le_pow_left₀ (by positivity : 0≤2*(u.val:ℝ)) lo 2
  have power : exp (-((g:ℝ)^2/4)*attenuation u) ≤ exp (((u.val-1:ℕ):ℝ)*(-8)) := by
    rw [attenuation_sine,k]
    apply exp_le_exp.mpr
    nlinarith only [sq,sq_nonneg ((u.val:ℝ)-2)]
  rw [exp_nat_mul] at power
  have p := power.trans (pow_le_pow_left₀ (exp_pos _).le exp_neg8 (u.val-1))
  obtain ⟨m,eqm⟩ := Nat.exists_eq_add_of_le j
  rw [eqm, Nat.add_comm 2 m] at p ⊢
  exact p

private theorem heat_even (u : ZMod g) (hu : u≠0) :
    attenuation (-u)=attenuation u := by
  let _ : NeZero u := ⟨hu⟩
  rw [attenuation_sine,attenuation_sine,val_neg_of_ne_zero,Nat.cast_sub u.val_lt.le]
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  rw [mul_sub,div_mul_cancel₀ _ gp.ne',sin_pi_sub]

private theorem two_shells (hg : 25≤g) (u : ZMod g) (hu : u≠0) :
    exp (-((g:ℝ)^2/4)*attenuation u) ≤ shell u.val+shell (-u).val := by
  by_cases h : 2*u.val≤g
  · exact (small_half hg u hu h).trans (le_add_of_nonneg_right (shell_nonneg _))
  let _ : NeZero u := ⟨hu⟩
  have r : 2*(-u).val≤g := by rw [val_neg_of_ne_zero]; have := u.val_lt; omega
  have e := small_half hg (-u) (neg_ne_zero.mpr hu) r
  rw [heat_even u hu] at e
  exact e.trans (le_add_of_nonneg_left (shell_nonneg _))

/-- The total nontrivial cyclic heat mass stays below 17/1000 for arbitrarily
large coprime moduli. The j-th pair with j≥2 contributes at most 2/2401^(j-1). -/
theorem heatMass_global (hg : 25≤g) (h : ℕ) (hc : h.Coprime g) :
    ∑ u ∈ univ.erase (0:ZMod g), heatWeight h u ≤ 17/1000 := by
  let U := ((ZMod.isUnit_iff_coprime h g).mpr hc).unit
  let f : ZMod g → ℝ := fun u => shell u.val
  let F : ZMod g → ℝ := fun u => f u+f (-u)
  have ep (u : ZMod g) : U.mulLeft u=(h:ZMod g)*u := by
    change (↑U:ZMod g)*u=_
    rw [IsUnit.unit_spec]
  trans ∑ u ∈ univ.erase (0:ZMod g), F (U.mulLeft u)
  · apply sum_le_sum
    intro u hu
    rw [ep]
    apply two_shells hg
    exact fun e => (mem_erase.mp hu).1 (((ZMod.isUnit_iff_coprime h g).mpr hc).mul_left_cancel (e.trans (mul_zero _).symm))
  trans ∑ u : ZMod g, F (U.mulLeft u)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => add_nonneg (shell_nonneg _) (shell_nonneg _))
  rw [Equiv.sum_comp U.mulLeft F]
  change (∑ u : ZMod g, (f u+f (-u))) ≤ _
  have negsum := Equiv.sum_comp (Equiv.neg (ZMod g)) f
  change (∑ u : ZMod g, f (-u))=∑ u, f u at negsum
  rw [sum_add_distrib,negsum]
  have inj := ZMod.val_injective g
  have vals : univ.image (ZMod.val : ZMod g → ℕ) ⊆ range g := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr u.val_lt
  have bounded : (∑ u : ZMod g, f u) ≤ ∑ j ∈ range g, shell j := by
    change (∑ u : ZMod g, shell u.val)≤_
    rw [←sum_image (f:=shell) (fun a _ b _ eq => inj eq)]
    exact sum_le_sum_of_subset_of_nonneg vals (fun j _ _ => shell_nonneg j)
  linarith only [bounded.trans (shell_sum g)]

theorem coordinateMass_global (hg : 25≤g) (h ell : ℕ) (hc : h.Coprime g) (hl : ell≤g) :
    ∑ u ∈ univ.erase (0:ZMod g), coordinateWeight h ell u ≤
      min ((ell:ℝ)/g) (1-(ell:ℝ)/g) * (17/1000) := by
  let p := min ((ell:ℝ)/g) (1-(ell:ℝ)/g)
  have gp : (0:ℝ)<g := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  have p0 : 0≤p := le_min (by positivity) (by
    have v : (ell:ℝ)≤g := by exact_mod_cast hl
    exact sub_nonneg.mpr ((div_le_one gp).mpr v))
  trans ∑ u ∈ univ.erase (0:ZMod g), p*heatWeight h u
  · apply sum_le_sum
    intro u hu
    have nz := (mem_erase.mp hu).1
    simp only [coordinateWeight,nz,ite_false]
    exact mul_le_mul_of_nonneg_right (hitMode_cap h ell hc hl u nz) (heatWeight_nonneg ..)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (heatMass_global hg h hc) p0

/-- The fully rational budget remains valid for all g≥25. -/
theorem uniform_le_qUniform_global {N : ℕ} (hg : 25≤g) (hc : (N+1).Coprime g) :
    uniformConstant N g≤(qUniform N g:ℝ) := by
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  rw [uniformConstant_eq_widthRec N g hc,qUniform]
  push_cast
  apply div_le_div_of_nonneg_right _ gp.le
  apply sum_le_sum
  intro ell hl
  have hl' : ell≤g := (mem_range.mp (mem_erase.mp hl).2).le
  have hr : (ell:ℝ)≤g := by exact_mod_cast hl'
  have p0 : 0≤min ((ell:ℝ)/g) (1-(ell:ℝ)/g) := le_min (by positivity) (sub_nonneg.mpr ((div_le_one gp).mpr hr))
  rw [qBudget_exact]
  exact widthRec_le_budget N ell _ _ (mul_nonneg p0 (by norm_num)) (by norm_num)
    (coordinateMass_global hg (N+1) ell hc hl') (heatPeak hg (N+1) hc) N 0 0 (by simp) (by simp)

open Shellsort.JK.Abel Shellsort.JK.Tail in
theorem global_high_area {n N : ℕ} (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) :
    |a*(∫ t in knot a 512..(1/2:ℝ), signedProfile n (N+1) g t)| ≤
      (297/5000)*(qUniform N g:ℝ) := by
  have bound := mul_le_mul half_exp_small (uniform_le_qUniform_global hg hc) (uniformConstant_nonneg N g)
    (by norm_num : (0:ℝ)≤33/20)
  have r := (actual_high_area hn hc hg a ha large).trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  simpa only [←mul_assoc,show (9/250:ℝ)*(33/20)=297/5000 by norm_num] using r

open Shellsort.JK.Abel in
theorem global_high_profile {n N : ℕ} (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (high : 1/4≤physicalScale n N g*(t*(1-t))) :
    |signedProfile n (N+1) g t| ≤
      ((33/20)*(qUniform N g:ℝ))*exp (-(194/5)*(physicalScale n N g*(t*(1-t))-1/4)) := by
  apply (actual_physical_clock_abs hn hc hg t ht high).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul half_exp_small (uniform_le_qUniform_global hg hc) (uniformConstant_nonneg N g) (by norm_num))
    (exp_pos _).le

end Shellsort.JK.Spectrum
end