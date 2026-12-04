import ClockTransfer
import CriticalWindowRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

def phaseScale (H G : ℕ) := (1/(G:ℝ)+(G:ℝ)/H)+1/sqrt H

def arcCoefficient := (2/π^2)*(9*π^2+1)+1
def referenceCoefficient (M : ℝ) := 1+(9*π^2+1)/(2*π^2)+3*(1+2*M)
def crossVarianceCoefficient (l M : ℝ) :=
  4*((1+sqrt (2/π))*(1+crossFloor l M))/crossFloor l M+2*sqrt (2/π)/sqrt (2*l)
def crossThirdCoefficient (l M : ℝ) :=
  4+8*Stein.errorConstant*visitThird M/crossFloor l M

def finalCoefficient (d : ℕ) (l M : ℝ) :=
  (4+2*Stein.errorConstant)+4*sqrt (2/π)/sqrt (heatFloor l)*arcCoefficient+
    ((d:ℝ)-1)*((2+2*sqrt M)+(crossThirdCoefficient l M+crossVarianceCoefficient l M*referenceCoefficient M))

private theorem total_numerator {H G m d : ℕ} (hp : 0<H) (gp : 0<G) (dp : 0<d) {l M : ℝ}
    (lp : 0<l) (clk : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    finalNumerator d H G m l M ≤ finalCoefficient d l M*phaseScale H G := by
  let Z := phaseScale H G
  let S := 1/(G:ℝ)+(G:ℝ)/H
  let T := 1/sqrt (H:ℝ)
  have S0 : 0≤S := by dsimp [S];positivity
  have T0 : 0≤T := by dsimp [T];positivity
  have ss : S≤Z := le_add_of_nonneg_right T0
  have tt : T≤Z := le_add_of_nonneg_left S0
  have m0 : 0≤M := (by positivity : 0≤((m+1:ℕ):ℝ)/(G:ℝ)^2).trans clk
  have d0 : 0≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have k0 : 0≤crossFloor l M := by dsimp [crossFloor];positivity
  have ec := Stein.errorConstant_nonneg
  have ac0 : 0≤arcCoefficient := by unfold arcCoefficient;positivity
  have rc0 : 0≤referenceCoefficient M := by dsimp [referenceCoefficient];positivity
  have cc0 : 0≤crossVarianceCoefficient l M := by dsimp [crossVarianceCoefficient];positivity
  have tc0 : 0≤crossThirdCoefficient l M := by dsimp [crossThirdCoefficient,visitThird];positivity
  have a : arcError G H≤arcCoefficient*Z :=
    (arc_error_window gp hp).trans (mul_le_mul_of_nonneg_left ss ac0)
  have r : referenceError G H m≤referenceCoefficient M*Z :=
    (reference_error_window gp hp clk).trans (mul_le_mul_of_nonneg_left ss rc0)
  have o : ownerError H G m≤(2+2*sqrt M)*Z := by
    apply (owner_error_window gp clk).trans
    exact (show (2+2*sqrt M)/sqrt H=(2+2*sqrt M)*T by dsimp [T];ring) ▸ mul_le_mul_of_nonneg_left tt (by positivity)
  have v : crossNumerator G H m l M≤(crossThirdCoefficient l M+crossVarianceCoefficient l M*referenceCoefficient M)*Z := by
    have eq : crossNumerator G H m l M=crossThirdCoefficient l M*T+crossVarianceCoefficient l M*referenceError G H m := by
      dsimp [T,crossNumerator,crossThirdCoefficient,crossVarianceCoefficient];ring
    rw [eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left tt tc0) (mul_le_mul_of_nonneg_left r cc0)).trans_eq (by ring)
  have w : sameNumerator H G l (2*Stein.errorConstant)≤
      ((4+2*Stein.errorConstant)+4*sqrt (2/π)/sqrt (heatFloor l)*arcCoefficient)*Z := by
    have eq : sameNumerator H G l (2*Stein.errorConstant)=(4+2*Stein.errorConstant)*T+
      (4*sqrt (2/π)/sqrt (heatFloor l))*arcError G H := by dsimp [sameNumerator,T];ring
    rw [eq];exact (add_le_add (mul_le_mul_of_nonneg_left tt (by positivity))
      (mul_le_mul_of_nonneg_left a (by positivity))).trans_eq (by ring)
  exact (add_le_add w (mul_le_mul_of_nonneg_left (add_le_add o v) d0)).trans_eq (by dsimp only [finalCoefficient];ring)

def windowCoefficient (d : ℕ) (l M : ℝ) := 2*finalCoefficient d l M+1/sqrt (2*π)+clockConstant d l M

/-- Real heat clock n/(dHG²), explicit O(1/sqrt H+1/G+G/H) true last-pass
error bound throughout the compact heat-clock interval. -/
theorem real_clock_last_error {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (hc : H.Coprime G) {l M : ℝ} (lp : 0<l) (lo : l≤((n/(d*H):ℕ):ℝ)/G^2)
    (clk : ((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    let lam := (n:ℝ)/(d*H:ℕ)/(G:ℝ)^2
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost
        (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H) -
        (J lam+((d:ℝ)-1)*L lam)| ≤ windowCoefficient d l M*phaseScale H G := by
  let x := ((n/(d*H):ℕ):ℝ)/G^2
  let y := (n:ℝ)/(d*H:ℕ)/(G:ℝ)^2
  let F := fun z => J z+((d:ℝ)-1)*L z
  have raw := fixed_divisor_last_error np dp hp gp hc lp lo clk
  have floor := floor_heat_clock (n:=n) (Nat.mul_pos dp hp) gp
  obtain ⟨xy,upper,dist⟩ := floor
  have smooth := heat_clock_lipschitz dp lp lo xy (upper.trans clk)
  have m0 : 0≤M := (lp.le.trans lo).trans ((xy.trans upper).trans clk)
  have d0 : 0≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have cl0 : 0≤clockConstant d l M := by dsimp [clockConstant];positivity
  have g1 : (1:ℝ)≤G := by exact_mod_cast gp
  have gpos : (0:ℝ)<G := by exact_mod_cast gp
  have gg : 1/(G:ℝ)^2≤1/(G:ℝ) := one_div_le_one_div_of_le gpos (by nlinarith only [mul_le_mul_of_nonneg_left g1 gpos.le])
  have gZ : 1/(G:ℝ)≤phaseScale H G := by
    unfold phaseScale
    have h0 : 0≤(G:ℝ)/H := by positivity
    linarith only [h0,show 0≤1/sqrt (H:ℝ) by positivity]
  have tr := smooth.trans (mul_le_mul_of_nonneg_left (dist.trans (gg.trans gZ)) cl0)
  have cap := total_numerator (d:=d) hp gp dp lp clk
  have q := mul_le_mul_of_nonneg_left gZ (by positivity : 0≤1/sqrt (2*π))
  change |_-F y|≤_
  apply (abs_sub_le _ (F x) _).trans
  rw [abs_sub_comm (F x) (F y)]
  apply (add_le_add raw tr).trans
  dsimp only [windowCoefficient]
  rw [show 1/(sqrt (2*π)*(G:ℝ))=(1/sqrt (2*π))*(1/(G:ℝ)) by ring]
  linarith only [mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤2),q]

/-- The same bound in the shape variable v, normally v=n^(1/4).
The final-pass theorem requires only a lower bound on the first gap H. -/
theorem shape_last_error {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (hc : H.Coprime G) {l M u a b c : ℝ} (lp : 0<l) (lo : l≤((n/(d*H):ℕ):ℝ)/G^2)
    (clk : ((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2≤M) (up : 0<u) (ap : 0<a) (cp : 0<c)
    (gl : a*u≤G) (gu : (G:ℝ)≤b*u) (hl : c*u^2≤H) :
    let lam := (n:ℝ)/(d*H:ℕ)/(G:ℝ)^2
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost
        (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H) -
        (J lam+((d:ℝ)-1)*L lam)| ≤ (windowCoefficient d l M*(1/a+b/c+1/sqrt c))/u := by
  have e := real_clock_last_error np dp hp gp hc lp lo clk
  have g := shape_scale up ap cp gl gu hl
  have h := sqrt_le_sqrt hl
  rw [sqrt_mul cp.le,sqrt_sq up.le] at h
  have h1 := one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr cp) up) h
  have scale : phaseScale H G≤(1/a+b/c+1/sqrt c)/u := (add_le_add g h1).trans_eq (by ring)
  have m0 : 0≤M := (by positivity : 0≤((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2).trans clk
  have d0 : 0≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have k0 : 0≤crossFloor l M := by dsimp [crossFloor];positivity
  have w0 : 0≤windowCoefficient d l M := by
    dsimp [windowCoefficient,finalCoefficient,clockConstant,referenceCoefficient,arcCoefficient,crossVarianceCoefficient,
      crossThirdCoefficient,visitThird];positivity [Stein.errorConstant_nonneg]
  exact e.trans ((mul_le_mul_of_nonneg_left scale w0).trans_eq (by ring))

end Shellsort.F09.Rate
end