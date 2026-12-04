import CrossCentered
import CrossFloor

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

private theorem scalar_window {A T F k s E B c : ℝ} (kp : 0<k) (sp : 0<s) (s1 : s≤1)
    (En : 0≤E) (Bn : 0≤B) (cn : 0≤c) (_a0 : 0≤A) (f0 : 0≤F) (cs : F≤sqrt A)
    (floor : k*s≤T) (approx : |A-T|≤E) (stein : 0<A → |F-c*sqrt A|≤B/A) :
    |F-c*sqrt A|≤(2*B/k+2*((1+c)*(1+k))*E/k)/s := by
  let K := (1+c)*(1+k)
  have Kn : 0≤K := by dsimp [K];positivity
  have ks : 0<k*s := mul_pos kp sp
  by_cases good : k*s/2≤A
  · have aPos : 0<A := (half_pos ks).trans_le good
    apply (stein aPos).trans
    have b := div_le_div_of_nonneg_left Bn (half_pos ks) good
    have add : 0≤2*K*E/k/s := by positivity
    apply b.trans
    rw [add_div]
    apply le_add_of_le_of_nonneg _ add
    apply le_of_eq;field_simp
  · have ak : A≤k := by linarith only [le_of_not_ge good,mul_le_of_le_one_right kp.le s1,kp.le]
    have rt : sqrt A≤1+k := by apply (sqrt_le_iff).mpr;constructor <;> nlinarith only [ak,kp.le,sq_nonneg k]
    have abs : |F-c*sqrt A| ≤ K := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg f0,abs_of_nonneg (mul_nonneg cn (sqrt_nonneg _))]
      dsimp [K]; linarith only [cs,rt,mul_le_mul_of_nonneg_left rt cn]
    have sE : k*s≤2*E := by linarith only [floor,(abs_le.mp approx).1,le_of_not_ge good]
    apply abs.trans
    apply (le_div_iff₀ sp).mpr
    have e : K*s≤2*K*E/k := by apply (le_div_iff₀ kp).mpr; nlinarith only [mul_le_mul_of_nonneg_left sE Kn]
    exact le_add_of_nonneg_of_le (by positivity) e

def crossFloor (l M : ℝ) := 2*(sqrt l/(16*π^2*(1+sqrt M)))

def crossNumerator (G H m : ℕ) (l M : ℝ) :=
  let k := crossFloor l M
  let c := sqrt (2/π)
  let E := referenceError G H m
  4/sqrt H + (2*((4*Stein.errorConstant)*visitThird M/sqrt H)/k +
    2*((1+c)*(1+k))*(2*E)/k) + c*(2*E)/sqrt (2*l)

/-- Complete independent fields, including their physical means and order
carry. The finite variance is allowed to vanish near threshold endpoints. -/
theorem cross_normal_error {H G j k m a b : ℕ} (hp : 0<H) (gp : 0<G) (hc : H.Coprime G)
    (hj : j<G) (hk : k<G) (ha : a≤H) (hb : b≤H) (near : |(a:ℝ)-b|≤1)
    {t carry l M : ℝ} (ht : t∈Set.Ioo 0 1) (ord : |carry|≤1) (lp : 0<l)
    (lo : l≤(m:ℝ)/G^2) (clk : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    |phasePairAbs H G j k m a b t carry/sqrt H-
      2/sqrt π*sqrt ((m:ℝ)/G^2*v t+W ((m:ℝ)/G^2*v t))| ≤ crossNumerator G H m l M/sqrt (v t) := by
  let Y := pairVariance H G j k m a b t
  let X := pairCentered H G j k m a b t
  let A := Y/(H:ℝ)
  let F := X/sqrt H
  let lam := (m:ℝ)/G^2
  let D := lam*v t
  let T := 2*(D+W D)
  let c := sqrt (2/π)
  let s := sqrt (v t)
  let d := crossFloor l M
  let E := 2*referenceError G H m
  let B := 4*Stein.errorConstant*visitThird M/sqrt H
  let Z := (2*B/d+2*((1+c)*(1+d))*E/d)
  have ht' : t∈Set.Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
  have vp : 0<v t := mul_pos ht.1 (sub_pos.mpr ht.2)
  have vh : v t≤1 := by unfold v;nlinarith only [sq_nonneg (t-1/2)]
  have sp : 0<s := sqrt_pos.mpr vp
  have s1 : s≤1 := sqrt_le_one.mpr vh
  have hpos : (0:ℝ)<H := by exact_mod_cast hp
  have hs : 0<sqrt (H:ℝ) := sqrt_pos.mpr hpos
  have Lhi : lam≤M := by
    apply le_trans _ clk; dsimp only [lam];gcongr; exact_mod_cast Nat.le_succ m
  have L0 : 0≤lam := lp.le.trans lo
  have m0 : 0≤M := L0.trans Lhi
  have e0 : 0≤E := by dsimp [E,referenceError];positivity
  have dn : 0<d := by dsimp [d,crossFloor];positivity
  have d0 : 0≤D := mul_nonneg L0 vp.le
  have B0 : 0≤B := by dsimp [B,visitThird];positivity [Stein.errorConstant_nonneg]
  have facts := pair_centered_bounds (a:=a) (b:=b) ht' gp hc hj hk clk
  obtain ⟨y0,x0,cs,st⟩ := facts
  have a0 : 0≤A := div_nonneg y0 hpos.le
  have xN : 0≤F := div_nonneg x0 hs.le
  have rt : sqrt A=sqrt Y/sqrt H := sqrt_div y0 _
  have fcap : F≤sqrt A := rt ▸ div_le_div_of_nonneg_right cs hs.le
  have dF : d*s≤T := by
    have fl := cross_window_floor lp lo Lhi ⟨vp.le,vh⟩
    dsimp only [d,crossFloor,T,D,s,lam] at *
    linarith only [fl,d0]
  have apr : |A-T|≤E := two_class_variance_error hp gp hc hj hk ha hb ht'
  have stein (pa : 0<A) : |F-c*sqrt A|≤B/A := by
    have yp : 0<Y := by by_contra! hy;exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hy hpos.le)) pa
    dsimp only [F,c]; rw [rt,←mul_div_assoc,←sub_div,abs_div,abs_of_pos hs]
    apply (div_le_div_of_nonneg_right (st yp) hs.le).trans_eq
    dsimp only [B,A,Y];field_simp;ring
  have nor := scalar_window dn sp s1 e0 B0 (sqrt_nonneg (2/π)) a0 xN fcap dF apr stein
  change |F-c*sqrt A|≤Z/s at nor
  have floor : 2*l*v t≤T := by
    have w0 := W_nonneg d0
    dsimp only [T,D] at *
    linarith only [w0,mul_le_mul_of_nonneg_right lo vp.le]
  have zpos : 0<2*l*v t := by positivity
  have root := (ArcAveraging.sqrt_variance_error a0 (zpos.trans_le floor)).trans
    (div_le_div₀ e0 apr (sqrt_pos.mpr zpos) (sqrt_le_sqrt floor))
  have shift := pair_shift (m:=m) ht' gp hj hk ha hb near ord
  have sh : |phasePairAbs H G j k m a b t carry/sqrt H-F|≤(4/sqrt H)/s := by
    dsimp only [F,X];rw [←sub_div,abs_div,abs_of_pos hs]
    apply (div_le_div_of_nonneg_right shift hs.le).trans
    apply (le_div_iff₀ sp).mpr; exact mul_le_of_le_one_right (by positivity) s1
  have nr : |c*sqrt A-c*sqrt T|≤(c*E/sqrt (2*l))/s := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left root (sqrt_nonneg _)).trans_eq
    rw [sqrt_mul (by positivity : 0≤2*l)]; dsimp [s];ring
  have target : 2/sqrt π*sqrt (D+W D)=c*sqrt T := by
    dsimp [c,T];rw [sqrt_div (by norm_num),sqrt_mul (by norm_num : 0≤(2:ℝ))]
    have two := sq_sqrt (by norm_num : 0≤(2:ℝ))
    field_simp;linear_combination -sqrt (D+W D)*two
  change |_ - 2/sqrt π*sqrt (D+W D)|≤_
  rw [target]
  apply ((abs_sub_le _ F _).trans (add_le_add sh ((abs_sub_le _ (c*sqrt A) _).trans (add_le_add nor nr)))).trans_eq
  dsimp [crossNumerator,Z,B,E,d,c,s];ring

end Shellsort.F09.Rate
end