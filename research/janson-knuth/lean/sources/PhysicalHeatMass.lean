import PhysicalHeatBudget
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Real ZMod Shellsort.JK.Mode
open scoped BigOperators
variable {g : ℕ} [NeZero g]

private theorem first_heat (hg : 25≤g) (u : ZMod g) (hu : u≠0) :
    Real.exp (-((g:ℝ)^2/4)*attenuation u) ≤ 1/125 := by
  have lo := mul_le_mul_of_nonneg_left (minimum_attenuation u hu) (sq_nonneg (g:ℝ))
  have rate := two_frequency_rate hg
  have cap : Real.exp (-((g:ℝ)^2/4)*attenuation u) ≤ Real.exp (-(97/20)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [lo,rate]
  apply cap.trans
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (x:=(97:ℝ)/20) (by norm_num) 12)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem heatPeak (hg : 25≤g) (h : ℕ) (hc : h.Coprime g) (u : ZMod g) (hu : u≠0) :
    heatWeight h u ≤ 1/125 := by
  apply first_heat hg
  exact fun e => hu (((ZMod.isUnit_iff_coprime h g).mpr hc).mul_left_cancel (e.trans (mul_zero _).symm))

omit [NeZero g] in
private theorem second_sine (hg : 25≤g) (u : ZMod g) (lo : 2≤u.val) (hi : u.val+2≤g) :
    6 ≤ (g:ℝ)*sin ((π/(g:ℝ))*(u.val:ℝ)) := by
  have gr : (25:ℝ)≤g := by exact_mod_cast hg
  have gp : 0<(g:ℝ) := by linarith
  let a := π/(g:ℝ)
  let x := a*(u.val:ℝ)
  have ap : 0≤a := by dsimp [a]; positivity
  have ag : a*(g:ℝ)=π := div_mul_cancel₀ _ gp.ne'
  have first : 2*a≤x := by
    have q := mul_le_mul_of_nonneg_left (show (2:ℝ)≤u.val by exact_mod_cast lo) ap
    simpa only [x,mul_comm] using q
  have last : x≤π-2*a := by
    have q := mul_le_mul_of_nonneg_left (show (u.val:ℝ)+2≤g by exact_mod_cast hi) ap
    rw [mul_add,ag] at q
    dsimp only [x]
    linarith
  have mono : sin (2*a) ≤ sin x := by
    by_cases h : x≤π/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h first
    · rw [←sin_pi_sub x]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have gb : (625:ℝ)≤(g:ℝ)^2 := by nlinarith [sq_nonneg ((g:ℝ)-25)]
  have cube : π^3≤64 := by nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 3]
  have error : 8*π^3/(6*(g:ℝ)^2) ≤ (1:ℝ)/6 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have estimate := mul_le_mul_of_nonneg_left (sin_ge_sub_cube (show 0≤2*a by positivity)) gp.le
  have ident : (g:ℝ)*(2*a-(2*a)^3/6)=2*π-8*π^3/(6*(g:ℝ)^2) := by dsimp [a]; field_simp; ring
  rw [ident] at estimate
  exact le_trans (by linarith [pi_gt_d2]) (mul_le_mul_of_nonneg_left mono gp.le)

theorem second_heat (hg : 25≤g) (u : ZMod g) (lo : 2≤u.val) (hi : u.val+2≤g) :
    Real.exp (-((g:ℝ)^2/4)*attenuation u) ≤ 1/1000000 := by
  have rate := pow_le_pow_left₀ (by norm_num : 0≤(6:ℝ)) (second_sine hg u lo hi) 2
  rw [attenuation_sine]
  have cap : Real.exp (-((g:ℝ)^2/4)*(2*sin ((π/(g:ℝ))*(u.val:ℝ))^2)) ≤ Real.exp (-18) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [rate]
  apply cap.trans
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  have e := pow_le_pow_left₀ (by norm_num : 0≤(5:ℝ)/2)
    (show (5:ℝ)/2≤exp 1 by linarith [Real.exp_one_gt_d9]) 18
  rw [← Real.exp_nat_mul] at e
  norm_num at e
  linarith only [e]

private def heatMajor (u : ZMod g) : ℝ :=
  (if u=(1:ZMod g) then 1/125 else 0) + (if u= ((g-1:ℕ):ZMod g) then 1/125 else 0) + 1/1000000

private theorem heat_le_major (hg : 25≤g) (u : ZMod g) (hu : u≠0) :
    Real.exp (-((g:ℝ)^2/4)*attenuation u) ≤ heatMajor u := by
  have pos : 0<u.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)
  have upper := u.val_lt
  have f := first_heat hg u hu
  unfold heatMajor
  by_cases l : u.val=1
  · have leq : u=1 := by rw [← ZMod.natCast_zmod_val u,l]; simp
    rw [ite_eq_left leq]
    split <;> linarith
  by_cases r : u.val=g-1
  · have req : u=((g-1:ℕ):ZMod g) := by rw [← ZMod.natCast_zmod_val u,r]
    rw [ite_eq_left req]
    split <;> linarith
  have e := second_heat hg u (by omega) (by omega)
  split <;> split <;> linarith

/-- All compact rows use g≤131. Only two exceptional residues contribute
as much as 1/125; all remaining residues contribute at most one millionth. -/
theorem heatMass (hg : 25≤g) (gu : g≤131) (h : ℕ) (hc : h.Coprime g) :
    ∑ u ∈ univ.erase (0:ZMod g), heatWeight h u ≤ 17/1000 := by
  let U := ((ZMod.isUnit_iff_coprime h g).mpr hc).unit
  have Up (u : ZMod g) : U.mulLeft u = (h:ZMod g)*u := by
    change (↑U:ZMod g)*u=_
    rw [IsUnit.unit_spec]
  trans ∑ u ∈ univ.erase (0:ZMod g), heatMajor (U.mulLeft u)
  · apply sum_le_sum
    intro u hu
    rw [Up]
    apply heat_le_major hg
    exact fun e => (mem_erase.mp hu).1 (((ZMod.isUnit_iff_coprime h g).mpr hc).mul_left_cancel (e.trans (mul_zero _).symm))
  trans ∑ u : ZMod g, heatMajor (U.mulLeft u)
  · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro u _ _
    unfold heatMajor
    split <;> split <;> norm_num
  rw [Equiv.sum_comp U.mulLeft heatMajor]
  simp [heatMajor,Finset.sum_add_distrib,ZMod.card]
  have gr : (g:ℝ)≤131 := by exact_mod_cast gu
  linarith

private theorem complementary_modes (mask : ZMod g → Bool) (u : ZMod g) :
    hitMode mask u + hitMode (fun x => !(mask x)) u = if u=0 then 1 else 0 := by
  rw [← weight_sum]
  simp only [hitMode, ←sum_add_distrib]
  exact sum_congr rfl (fun x _ => by by_cases hx : mask x=true <;> simp [hx])

private theorem mode_le_zero (mask : ZMod g → Bool) (u : ZMod g) :
    ‖hitMode mask u‖≤(hitMode mask 0).re := by
  unfold hitMode
  apply (norm_sum_le ..).trans
  rw [Complex.re_sum]
  apply sum_le_sum
  intro x _
  cases mask x <;> simp [weight]

theorem hitMode_cap (h ell : ℕ) (hc : h.Coprime g) (hl : ell≤g)
    (u : ZMod g) (hu : u≠0) :
    ‖hitMode (physicalMask (g:=g) h ell) u‖≤min ((ell:ℝ)/g) (1-(ell:ℝ)/g) := by
  let H := physicalMask (g:=g) h ell
  have z : (hitMode H 0).re=(ell:ℝ)/g := by
    rw [physicalMask_zero_mode h ell hc hl]
    simp
  have comp := complementary_modes H u
  simp only [hu,ite_false] at comp
  have cz := congrArg Complex.re (complementary_modes H 0)
  simp only [ite_true,Complex.add_re,Complex.one_re,z] at cz
  apply le_min
  · exact (mode_le_zero H u).trans_eq z
  · have e := mode_le_zero (fun x => !(H x)) u
    rw [eq_neg_of_add_eq_zero_left comp,norm_neg]
    linarith only [e,cz]

theorem coordinateMass (hg : 25≤g) (gu : g≤131) (h ell : ℕ) (hc : h.Coprime g) (hl : ell≤g) :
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
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (heatMass hg gu h hc) p0

end Shellsort.JK.Spectrum
end