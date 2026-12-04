import PhysicalLowRefinement
noncomputable section
namespace Shellsort.JK.Spectrum
open ZMod
set_option maxHeartbeats 1500000
variable {g : ℕ} [NeZero g]

def commonFade (u : ZMod g) (s M : ℝ) :=
  Real.exp (-s*(1-1/M)*(1-s/M)*attenuation u)

private theorem fade_mono (u : ZMod g) {s M m : ℝ} (h1 : 1≤M) (hm : M≤m)
    (s0 : 0≤s) (sM : s≤M) :
    Real.exp (-(m-1)*(s/m)*(1-s/m)*attenuation u)≤commonFade u s M := by
  have Mp : 0<M := by linarith
  have mp := Mp.trans_le hm
  have q1 := one_div_le_one_div_of_le Mp hm
  have qs := div_le_div_of_nonneg_left s0 Mp hm
  have d1 : 0≤1-1/M := by have := (div_le_one Mp).mpr h1; linarith
  have ds : 0≤1-s/M := sub_nonneg.mpr ((div_le_one Mp).mpr sM)
  have md := mul_le_mul (sub_le_sub_left q1 1) (sub_le_sub_left qs 1) ds (by linarith)
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left md s0) (attenuation_nonneg u)
  apply Real.exp_le_exp.mpr
  have ratio : (m-1)*(s/m)=s*(1-1/m) := by field_simp
  rw [neg_mul,ratio]
  linarith only [prod]

private theorem against_refinement (u : ZMod g) {m L : ℕ} (hm : 0<m) (hL : 0<L)
    {s M : ℝ} (h1 : 1≤M) (hMm : M≤m) (s0 : 0≤s) (sM : s≤M) :
    ‖binFactor u (s/((m*L:ℕ):ℝ))^(m*L)-binFactor u (s/m)^m‖ ≤
      s^2/(2*(m:ℝ))*‖stdAddChar u-1‖^2*commonFade u s M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  push_cast at hMm ⊢
  let m : ℝ := n+1
  have mp : 0<m := by dsimp [m]; positivity
  have tunit : s/m∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg s0 mp.le,(div_le_one mp).mpr (sM.trans hMm)⟩
  have R := bernoulli_refinement u n L hL tunit
  have src : binFactor u (s/(((n+1)*L:ℕ):ℝ))^((n+1)*L)=
      (binFactor u ((s/m)/L)^L)^(n+1) := by
    rw [←pow_mul]
    congr 1
    · congr 1
      push_cast
      rw [div_div]
    · exact Nat.mul_comm _ _
  push_cast at src
  rw [src]
  change ‖(binFactor u (s/m/L)^L)^(n+1)-binFactor u (s/m)^(n+1)‖≤_
  apply R.trans
  have fr := fade_mono u h1 (show M≤m from hMm) s0 sM
  have id : (n:ℝ)=m-1 := by dsimp [m]; ring
  rw [id]
  have cf : (m-1+1)*(s/m)^2*‖stdAddChar u-1‖^2/2 =
      s^2/(2*m)*‖stdAddChar u-1‖^2 := by field_simp; ring
  rw [cf,sub_add_cancel]
  change _ ≤ s^2/(2*m)*‖stdAddChar u-1‖^2*commonFade u s M
  exact mul_le_mul_of_nonneg_left fr (by positivity)

/-- Uniform fixed-mean characteristic comparison of arbitrary positive lengths.
There is no relation required between the two source sizes. -/
theorem matched_character (u : ZMod g) {m K : ℕ} (hm : 0<m) (hK : 0<K)
    {s M : ℝ} (h1 : 1≤M) (hMm : M≤m) (hMK : M≤K) (s0 : 0≤s) (sM : s≤M) :
    ‖binFactor u (s/m)^m-binFactor u (s/K)^K‖ ≤
    (s^2/2*(1/(m:ℝ)+1/(K:ℝ))*‖stdAddChar u-1‖^2)*commonFade u s M := by
  have A := against_refinement u hm hK h1 hMm s0 sM
  have B := against_refinement u hK hm h1 hMK s0 sM
  rw [Nat.mul_comm K m] at B
  rw [norm_sub_rev] at A
  apply (norm_sub_le_norm_sub_add_norm_sub (binFactor u (s/m)^m)
    (binFactor u (s/((m*K:ℕ):ℝ))^(m*K)) (binFactor u (s/K)^K)).trans
  apply (add_le_add A B).trans_eq
  ring

private theorem adjacent_factor (u : ZMod g) (l : ℕ) {m : ℕ} (hm : 0<m) (lm : m≤l+1)
    {s M : ℝ} (h1 : 1≤M) (hMm : M≤m) (s0 : 0≤s) (sM : s≤M) :
    ‖binFactor u (s/m)^(l+1)-binFactor u (s/m)^l‖ ≤
      ((s/m)*‖stdAddChar u-1‖)*commonFade u s M := by
  let p := s/(m:ℝ)
  let v := binFactor u p
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have p0 : 0≤p := div_nonneg s0 mp.le
  have p1 : p≤1 := (div_le_one mp).mpr (sM.trans hMm)
  have le : ((m:ℝ)-1)≤l := by exact_mod_cast (show (m:ℤ)-1≤l by omega)
  have fac : ‖v-1‖=p*‖stdAddChar u-1‖ := by
    dsimp only [v,binFactor]
    rw [show 1-(p:ℂ)+(p:ℂ)*stdAddChar u-1=(p:ℂ)*(stdAddChar u-1) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p0]
  have damping : ‖v‖^l ≤ commonFade u s M := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (bernoulli_norm_exp p u) _).trans
    rw [←Real.exp_nat_mul]
    apply le_trans _ (fade_mono u h1 hMm s0 sM)
    apply Real.exp_le_exp.mpr
    have b := mul_le_mul_of_nonneg_right le (mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1))
      (attenuation_nonneg u))
    change (l:ℝ)*(-p*(1-p)*attenuation u)≤ -((m:ℝ)-1)*p*(1-p)*attenuation u
    linarith only [b]
  change ‖v^(l+1)-v^l‖≤_
  rw [show v^(l+1)-v^l=(v-1)*v^l by ring,norm_mul,norm_pow,fac]
  exact mul_le_mul_of_nonneg_left damping (mul_nonneg p0 (norm_nonneg _))

/-- The actual ragged/deleted source at any origin has this common nonzero-mode
error for every m ≥ M. The additional fine reference length K is arbitrary. -/
theorem physical_source_character_error (u : ZMod g) {l m K : ℕ}
    (hm : 0<m) (hK : 0<K) (lm : l≤m+1) (ml : m≤l+1)
    {s M : ℝ} (h1 : 1≤M) (hMm : M≤m) (hMK : M≤K) (s0 : 0≤s) (sM : s≤M) :
    ‖binFactor u (s/m)^l-binFactor u (s/K)^K‖ ≤
    (s^2/2*(1/M+1/(K:ℝ))*‖stdAddChar u-1‖^2+
      (s/M)*‖stdAddChar u-1‖)*commonFade u s M := by
  let w := ‖stdAddChar u-1‖
  let E := commonFade u s M
  have wp : 0≤w := norm_nonneg _
  have ep : 0≤E := (Real.exp_pos _).le
  have mp : 0<M := by linarith
  have dle := div_le_div_of_nonneg_left s0 mp hMm
  have cc : ‖binFactor u (s/m)^l-binFactor u (s/m)^m‖≤((s/m)*w)*E := by
    rcases (show l+1=m ∨ l=m ∨ l=m+1 by omega) with lo | eq | hi
    · have A := adjacent_factor u l hm ml h1 hMm s0 sM
      have eqp := congrArg (fun i : ℕ => binFactor u (s/m)^i) lo
      change binFactor u (s/m)^(l+1)=binFactor u (s/m)^m at eqp
      rw [eqp,norm_sub_rev] at A
      exact A
    · subst l
      rw [sub_self,norm_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg s0 (Nat.cast_nonneg _)) wp) ep
    · subst l
      exact adjacent_factor u m hm (by omega) h1 hMm s0 sM
  have term := matched_character u hm hK h1 hMm hMK s0 sM
  have q1 := one_div_le_one_div_of_le mp hMm
  have left := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dle wp) ep
  have right := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add q1 (le_refl (1/(K:ℝ)))) (by positivity : 0≤s^2/2))
    (sq_nonneg w)) ep
  apply (norm_sub_le_norm_sub_add_norm_sub _ (binFactor u (s/m)^m) _).trans
  calc
    _ ≤ _ := add_le_add (cc.trans left) (term.trans right)
    _ = _ := by dsimp only [w,E]; ring

end Shellsort.JK.Spectrum
end