import FourPhase

noncomputable section
namespace Shellsort.JK.ThreePhase

/-- Real coordinates of x+d√(-3) for the three rotations. -/
structure Eisen where
  x : ℝ
  d : ℝ

def evaluated (z : Eisen) : ℂ := ⟨z.x,Real.sqrt 3*z.d⟩
def mulE (z w : Eisen) : Eisen :=
  ⟨z.x*w.x-3*z.d*w.d,z.x*w.d+z.d*w.x⟩
def cubeE (z : Eisen) := mulE (mulE z z) z
def normE (z : Eisen) := z.x^2+3*z.d^2
def start (t : ℝ) : Eisen := ⟨1-3*t/2,t/2⟩
def conjugate (z : Eisen) : Eisen := ⟨z.x,-z.d⟩
def rot (s j : ℕ) (z : Eisen) : ℝ :=
  match (s+3-j)%3 with
  | 0 => z.x
  | 1 => (-z.x-3*z.d)/2
  | _ => (-z.x+3*z.d)/2

/-- Characteristic-function coordinates for a whole source and a pivot source
with its marked trial removed. The latter probabilities are all multiplied by B. -/
def whole (t : ℝ) (z : Eisen) (s j : ℕ) : ℝ :=
  (1+2*rot s j (if s<2 then mulE (start t) z else z))/3

def pivotB (t : ℝ) (z : Eisen) (o j : ℕ) : ℝ :=
  if o<2 then B t*(1+2*rot o j z)/3
  else (B t+2*rot o j (mulE (conjugate (start t)) z))/3

/-- Each possible pivot in source o contributes the average of the two target
phases j and j-1. Its number of physical slots is m+1, m+1, m, m. -/
def weightB (m t : ℝ) (z : Eisen) (o j : ℕ) : ℝ :=
  (m+(if o<2 then 1 else 0))*(pivotB t z o j+pivotB t z o ((j+2)%3))/2

/-- The three factorial moments for three independent Bernoulli sources,
subtracted from their fair ternary counterparts. -/
def differences (k : ℕ) (a b c : ℝ) : ℝ :=
  match k with
  | 0 => 1-a-b-c
  | 1 => 1/3-a*b-a*c-b*c
  | _ => 1/27-a*b*c

/-- k=0,1,2 gives B times D₁,D₂,D₃. -/
def momentB (m t : ℝ) (z : Eisen) (k : ℕ) : ℝ :=
  ∑ o : Fin 4, ∑ j : Fin 3, weightB m t z o.val j.val *
    differences k
      (whole t z (o.succAbove (0:Fin 3)).val j.val)
      (whole t z (o.succAbove (1:Fin 3)).val j.val)
      (whole t z (o.succAbove (2:Fin 3)).val j.val)

def coeffE (a b : ℝ) : Eisen := ⟨a-b/2,b/2⟩
def cJ (m t : ℝ) := coeffE (9*m*(t-1)+6*t-3) ((9*m+6)*(2*t-1))
def cH (m t : ℝ) := coeffE (4*m*(3*t^2-2)+12*t-4) (12*(m+1)*(2*t-1))
def radialB (R : ℝ) (C z : Eisen) (S t : ℝ) : ℝ :=
  R*normE z+2*B t*(mulE C (cubeE z)).x+S*normE z^2

theorem norm_eval (z : Eisen) : ‖evaluated z‖^2=normE z := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  dsimp [evaluated,normE]
  linear_combination z.d^2 * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)

theorem mul_eval (v z : Eisen) : evaluated (mulE v z) = evaluated v*evaluated z := by
  apply Complex.ext
  · rw [Complex.mul_re]
    dsimp [evaluated,mulE]
    linear_combination v.d*z.d * Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  · rw [Complex.mul_im]
    dsimp [evaluated,mulE]
    ring

theorem cube_eval (z : Eisen) : evaluated (cubeE z) = evaluated z ^3 := by
  simp only [cubeE,mul_eval]
  ring

theorem coeff_eval (a b : ℝ) : evaluated (coeffE a b) = coeff a b := by
  apply Complex.ext
  · rfl
  · dsimp [coeffE,coeff,evaluated]; ring

theorem radial_eval (R S t : ℝ) (C z : Eisen) :
    radialB (B t*R) C z (B t*S) t = B t * ray R (evaluated C) (evaluated z) S := by
  unfold radialB ray
  rw [←norm_eval, show (mulE C (cubeE z)).x= (evaluated (mulE C (cubeE z))).re by rfl,
    mul_eval,cube_eval]
  ring

end Shellsort.JK.ThreePhase
end
