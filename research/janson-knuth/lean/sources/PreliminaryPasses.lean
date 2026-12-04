import Shellsort.FirstPassCostBounds
import Shellsort.F09SecondLimit
import WallisError

noncomputable section
namespace Shellsort.F09.Rate
open Real F09Second

theorem first_error (n h : ℕ) (hh : 0<h) :
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh : ℝ)) -
       (n:ℝ)^2/(4*h)| ≤ (n:ℝ)/4 := by
  have z := uniform_firstPassCost_bounds n h hh
  rw [abs_le]
  constructor <;> linarith only [z.1,z.2,Nat.cast_nonneg (α:=ℝ) n]

/-- Rounding the mean source length changes its square root by at most one. -/
theorem sqrt_source_length {n h : ℕ} (hh : 0<h) :
    sqrt (n/h : ℕ) ≤ sqrt n / sqrt h ∧ sqrt n / sqrt h ≤ sqrt (n/h : ℕ)+1 := by
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have decomp : (n%h:ℕ)+(h:ℝ)*(n/h:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n h
  have rem : (n%h:ℕ) < (h:ℝ) := by exact_mod_cast Nat.mod_lt n hh
  have lower : ((n/h:ℕ):ℝ) ≤ n/h := (le_div_iff₀ hr).mpr (by nlinarith only [decomp, Nat.cast_nonneg (α:=ℝ) (n%h)])
  have upper : (n:ℝ)/h ≤ (n/h:ℕ)+1 := (div_le_iff₀ hr).mpr (by linarith only [decomp,rem])
  rw [← sqrt_div (Nat.cast_nonneg n)]
  refine ⟨sqrt_le_sqrt lower, (sqrt_le_sqrt upper).trans ?_⟩
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n/h)), sqrt_nonneg ((n/h:ℕ):ℝ)]

/-- Explicit finite error for the second executed pass. The gaps may have any gcd. -/
theorem second_error (n h g : ℕ) (hh : 0<h) (hg : 0<g) (gh : g≤h) :
    let H := (h:ℝ)/g
    let X := (sqrt π/8)*(sqrt n/sqrt h)
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ)) -
       n*(H*X)| ≤ n*(3*H+X) := by
  dsimp only
  let H := (h:ℝ)/g
  let P := integratedDifference (n/h)/2
  let X := (sqrt π/8)*(sqrt n/sqrt h)
  let M := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ))
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hH : 0≤H := by dsimp [H]; positivity
  have hX : 0≤X := by dsimp [X]; positivity
  have c : 0≤sqrt π/8 := by positivity
  have cb : sqrt π/8≤1/2 := by
    have b := sqrt_le_sqrt pi_lt_four.le
    norm_num at b
    linarith
  have f := sqrt_source_length (n:=n) hh
  have w := FourPass.integrated_error (n/h)
  have px : P≤X ∧ X≤P+1 := by
    dsimp only [P,X]
    constructor
    · linarith only [w.1,mul_le_mul_of_nonneg_left f.1 c]
    · linarith only [w.2,mul_le_mul_of_nonneg_left f.2 c,cb]
  have u := uniform_second_bounds n h g hh hg gh
  change (n:ℝ)*((H-1)*P-2*H)≤M ∧ M≤n*(H*P+2*H) at u
  have nH := mul_nonneg hn hH
  change |M-(n:ℝ)*(H*X)| ≤ n*(3*H+X)
  apply abs_le.mpr
  constructor
  · linarith only [u.1,mul_le_mul_of_nonneg_left px.2 nH,mul_le_mul_of_nonneg_left px.1 hn]
  · linarith only [u.2,mul_le_mul_of_nonneg_left px.1 nH,nH,mul_nonneg hn hX]

end Shellsort.F09.Rate
end
