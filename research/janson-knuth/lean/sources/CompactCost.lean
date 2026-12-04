import ShapeClock
import TotalWindow
import FinalWindow

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- One constant for both actual counters and every length in a compact positive
rectangle at a fixed common divisor. The right side is C n^{5/4} in original units. -/
theorem compact_cost_bound (d : ℕ) (dp : 0<d) {U : ℝ} (up : 1≤U) :
    ∃ C : ℝ, 0<C ∧ ∀ (n H G : ℕ) (hp : 0<H) (gp : 0<G) (_ : G≤H) (_ : d*H≤n) (_ : H.Coprime G)
      (A B : ℝ), 1≤A*U → 1≤B*U → A≤U → B≤U →
      ((d*H:ℕ):ℝ)=A*sqrt n → ((d*G:ℕ):ℝ)=B*sqrt (sqrt n) →
      let main := K d A B * ((n:ℝ)*sqrt n)
      let bound := C*((n:ℝ)*sqrt (sqrt n))
      |uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))-main|≤bound ∧
      |uniformAverage (fun p : RankPlacement n => (threePassComparisonCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))-main|≤bound := by
  have ur : 0<U := by linarith
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  let x := 1/(U*d)
  let y := U/d
  let l := 1/(2*U^3)
  let m := (d:ℝ)^2*U^3+1
  let T := windowCoefficient d l m*(1/x+y/x+1/sqrt x)
  let C := 1/4+3*U^2+U+U^2*|T|+3
  have xp : 0<x := by dsimp [x]; positivity
  have lp : 0<l := by dsimp [l]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n H G hp gp gh hn cop A B al bl au bu he ge
  have ap : 0<A := pos_of_mul_pos_left (by linarith : 0<A*U) ur.le
  have bp : 0<B := pos_of_mul_pos_left (by linarith : 0<B*U) ur.le
  have np : 0<n := (Nat.mul_pos dp hp).trans_le hn
  let s := sqrt (n:ℝ)
  let v := sqrt s
  let P := B*sqrt A/(d*sqrt d)
  have nr : 1≤(n:ℝ) := by exact_mod_cast np
  have sr : 1≤s := by simpa [s] using sqrt_le_sqrt nr
  have vr : 1≤v := by simpa [v] using sqrt_le_sqrt sr
  have sp : 0<s := by linarith
  have vp : 0<v := by linarith
  have vs : v^2=s := sq_sqrt sp.le
  have clocks := rectangle_clock dp hp gp hn ap bp up al bl au bu he ge
  have g := ge
  rw [Nat.cast_mul] at g
  change (d:ℝ)*G=B*v at g
  have h := he
  rw [Nat.cast_mul] at h
  change (d:ℝ)*H=A*s at h
  have gl : x*v≤G := by
    dsimp [x]; rw [one_div_mul_eq_div,div_le_iff₀ (mul_pos ur dr)]
    nlinarith only [congrArg (fun z : ℝ => z*U) g,mul_le_mul_of_nonneg_right bl vp.le]
  have gu : (G:ℝ)≤y*v := by
    dsimp [y]; rw [div_mul_eq_mul_div,le_div_iff₀ dr]
    linarith only [g,mul_le_mul_of_nonneg_right bu vp.le]
  have hl : x*v^2≤H := by
    dsimp [x]; rw [one_div_mul_eq_div,div_le_iff₀ (mul_pos ur dr),vs]
    nlinarith only [congrArg (fun z : ℝ => z*U) h,mul_le_mul_of_nonneg_right al sp.le]
  have last := shape_last_error np dp hp gp cop lp clocks.1 clocks.2 vp xp xp gl gu hl
  dsimp only at last
  rw [geometric_clock np dp hp gp ap bp he ge] at last
  have total := total_error_of_last np dp hp gp gh ap bp up au al bl he ge last
  let M := uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))
  let Z := uniformAverage (fun p : RankPlacement n => (threePassComparisonCost p (d*H) (d*G) (by positivity) (by positivity):ℝ))
  let E := (1/4+3*U^2+U)/v+P*(T/v)
  change |M/((n:ℝ)*s)-K d A B|≤E ∧ |Z/((n:ℝ)*s)-K d A B|≤E+3/s at total
  have d1 : (1:ℝ)≤d := by exact_mod_cast dp
  have sd : 1≤sqrt (d:ℝ) := by simpa using sqrt_le_sqrt d1
  have den : 1≤(d:ℝ)*sqrt d := by simpa using mul_le_mul d1 sd (by norm_num) dr.le
  have su : sqrt A≤U := sqrt_le_iff.mpr ⟨ur.le,by nlinarith only [au,mul_le_mul_of_nonneg_right up ur.le]⟩
  have pn : 0≤P := by dsimp [P]; positivity
  have pu : P≤U^2 := by
    apply (div_le_iff₀ (mul_pos dr (sqrt_pos.mpr dr))).mpr
    nlinarith only [mul_le_mul bu su (sqrt_nonneg _) ur.le,mul_le_mul_of_nonneg_left den (sq_nonneg U)]
  have err : E+3/s≤C/v := by
    have pT := (mul_le_mul_of_nonneg_left (le_abs_self T) pn).trans
      (mul_le_mul_of_nonneg_right pu (abs_nonneg T))
    have overhead : 3/s≤3/v := div_le_div_of_nonneg_left (by norm_num) vp
      (by nlinarith only [vs,mul_le_mul_of_nonneg_left vr vp.le])
    dsimp [E,C]
    linarith only [div_le_div_of_nonneg_right pT vp.le,overhead,
      show (1/4+3*U^2+U+U^2*|T|+3)/v=(1/4+3*U^2+U)/v+U^2*|T|/v+3/v by ring,
      show P*(T/v)=P*T/v by ring]
  have lift (z : ℝ) (e : |z/((n:ℝ)*s)-K d A B|≤C/v) :
      |z-K d A B*((n:ℝ)*s)|≤C*((n:ℝ)*v) := by
    have ns : 0<(n:ℝ)*s := mul_pos (by linarith) sp
    rw [←mul_div_cancel_right₀ (K d A B) ns.ne',←sub_div,abs_div,abs_of_pos ns,div_le_iff₀ ns] at e
    exact e.trans_eq (by rw [←vs]; field_simp)
  exact ⟨lift M (total.1.trans ((le_add_of_nonneg_right (by positivity : 0≤3/s)).trans err)),
         lift Z (total.2.trans err)⟩

end Shellsort.F09.Rate
end
