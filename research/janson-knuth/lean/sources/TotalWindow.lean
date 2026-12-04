import PreliminaryWindow
import FixedDivisorRate
import Shellsort.ThreePassOptimalMean

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- Transfer a finite last-pass estimate to both executed three-pass counters.
The geometric last-pass coefficient is exactly the ratio of its two normalizations. -/
theorem total_error_of_last {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G) (gh : G≤H)
    {A B U : ℝ} (ap : 0<A) (bp : 0<B) (up : 1≤U) (hi : A≤U) (lo : 1≤A*U) (blo : 1≤B*U)
    (he : ((d*H:ℕ):ℝ)=A*sqrt n) (ge : ((d*G:ℕ):ℝ)=B*sqrt (sqrt n))
    {F E : ℝ} (last : |uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H)-F|≤E) :
    let P := B*sqrt A/(d*sqrt d)
    let main := 1/(4*A)+c*sqrt A/B+P*F
    let v := sqrt (sqrt n)
    let S := (n:ℝ)*sqrt n
    let bound := (1/4+3*U^2+U)/v+P*E
    |uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))/S-main|≤bound ∧
    |uniformAverage (fun p : RankPlacement n => (threePassComparisonCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))/S-main|≤bound+3/sqrt n := by
  let h := d*H
  let g := d*G
  have hpos : 0<h := Nat.mul_pos dp hp
  have gpos : 0<g := Nat.mul_pos dp gp
  let v := sqrt (sqrt (n:ℝ))
  let s := sqrt (n:ℝ)
  let P := B*sqrt A/(d*sqrt d)
  have pn : 0≤P := by dsimp [P]; positivity
  let M := uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p h g hpos gpos:ℝ))
  let C := uniformAverage (fun p : RankPlacement n => (threePassComparisonCost p h g hpos gpos:ℝ))
  let Z := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
  have nh : 0<(n:ℝ) := by exact_mod_cast np
  have sp : 0<s := sqrt_pos.mpr nh
  have dn : 0<(d:ℝ) := by exact_mod_cast dp
  have vs : v^2=s := sq_sqrt sp.le
  have hh := congrArg sqrt he
  rw [Nat.cast_mul,sqrt_mul dn.le,sqrt_mul ap.le] at hh
  change sqrt d*sqrt H=sqrt A*v at hh
  have gg := ge
  rw [Nat.cast_mul] at gg
  change (d:ℝ)*G=B*v at gg
  have pe : P*s=(G:ℝ)*sqrt H := by
    dsimp only [P]
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity : (d:ℝ)*sqrt d≠0),←vs]
    calc B*sqrt A*v^2 = (B*v)*(sqrt A*v) := by ring
         _ = _ := by rw [← gg,← hh]; ring
  have zl : |Z/((n:ℝ)*s)-P*F|≤P*E := by
    have e : P*(Z/((n:ℝ)*G*sqrt H))=Z/((n:ℝ)*s) := by
      field_simp
      nlinarith only [pe,congrArg (fun x : ℝ => Z*x) pe]
    rw [←e,←mul_sub,abs_mul,abs_of_nonneg pn]
    exact mul_le_mul_of_nonneg_left last pn
  have prelim := first_two_window np hpos gpos (Nat.mul_le_mul_left d gh) ap bp up hi lo blo he ge
  let main := 1/(4*A)+c*sqrt A/B+P*F
  let bound := (1/4+3*U^2+U)/v+P*E
  have moves : |M/((n:ℝ)*s)-main|≤bound := by
    dsimp only [M,main,bound]
    rw [uniform_threePassInsertionCost_decomposition,add_div,add_div]
    rw [abs_le] at zl ⊢
    obtain ⟨e1,e2⟩ := prelim
    rw [abs_le] at e1 e2
    constructor <;> linarith only [e1.1,e1.2,e2.1,e2.2,zl.1,zl.2,
      show (1/4+3*U^2+U)/v=1/(4*v)+(3*U^2+U)/v by ring]
  change |M/((n:ℝ)*s)-main|≤bound ∧ |C/((n:ℝ)*s)-main|≤bound+3/s
  have c := uniform_threePassComparisonCost_bounds n h g hpos gpos
  change M≤C ∧ C≤M+3*n at c
  have ns := (mul_pos nh sp).le
  have l := div_le_div_of_nonneg_right c.1 ns
  have u := div_le_div_of_nonneg_right c.2 ns
  rw [add_div,show (3*(n:ℝ))/((n:ℝ)*s)=3/s by field_simp] at u
  exact ⟨moves,abs_le.mpr ⟨by linarith only [l,(abs_le.mp moves).1,show (0:ℝ)≤3/s by positivity],
    by linarith only [u,(abs_le.mp moves).2]⟩⟩

/-- Both true means, uniformly in a finite critical window, with the floor clock. -/
theorem total_finite_error {n d H G : ℕ} (np : 0<n) (dp : 0<d) (hp : 0<H) (gp : 0<G) (gh : G≤H)
    {A B U : ℝ} (ap : 0<A) (bp : 0<B) (up : 1≤U) (hi : A≤U) (lo : 1≤A*U) (blo : 1≤B*U)
    (he : ((d*H:ℕ):ℝ)=A*sqrt n) (ge : ((d*G:ℕ):ℝ)=B*sqrt (sqrt n))
    (cop : H.Coprime G) {l M : ℝ} (lp : 0<l) (low : l≤((n/(d*H):ℕ):ℝ)/G^2)
    (upper : ((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    let m := n/(d*H)
    let lam := (m:ℝ)/G^2
    let F := J lam+((d:ℝ)-1)*L lam
    let E := 2*finalNumerator d H G m l M+1/(sqrt (2*π)*(G:ℝ))
    let P := B*sqrt A/(d*sqrt d)
    let main := 1/(4*A)+c*sqrt A/B+P*F
    let v := sqrt (sqrt n)
    let S := (n:ℝ)*sqrt n
    let bound := (1/4+3*U^2+U)/v+P*E
    |uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))/S-main|≤bound ∧
    |uniformAverage (fun p : RankPlacement n => (threePassComparisonCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))/S-main|≤bound+3/sqrt n := by
  exact total_error_of_last np dp hp gp gh ap bp up hi lo blo he ge
    (fixed_divisor_last_error np dp hp gp cop lp low upper)

end Shellsort.F09.Rate
end
