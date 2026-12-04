import FourProbability
import G3Blocks
import G3Median

noncomputable section
namespace Shellsort.JK.ThreePhase

theorem residue_unit {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (l : ℕ) (s j : Fin 3) :
    residue t l s j ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing s with
  | zero => by_cases e : s=j <;> simp [residue,e]
  | succ l ih =>
    rw [residue]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ih s).1)
        (mul_nonneg ht.1 (ih (color (s.val+1))).1)
    · have left := mul_le_mul_of_nonneg_left (ih s).2 (sub_nonneg.mpr ht.2)
      have right := mul_le_mul_of_nonneg_left (ih (color (s.val+1))).2 ht.1
      linarith

theorem residue_all_sources (t : ℝ) (l : ℕ) (j : Fin 3) :
    residue t l 0 j+residue t l 1 j+residue t l 2 j=1 := by
  simp only [probability_closed]
  fin_cases j <;> norm_num [rot] <;> ring

theorem residue_rotate (t : ℝ) (l : ℕ) (s j d : Fin 3) :
    residue t l (color (s.val+d.val)) (color (j.val+d.val)) = residue t l s j := by
  simp only [probability_closed]
  fin_cases s <;> fin_cases j <;> fin_cases d <;> norm_num [color,rot]

/-- For each actual target, three unmarked sources of the same length can
be flattened before any convex four-point test. -/
theorem actual_triple_le {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (l : ℕ) (j : Fin 3)
    {f₀ f₁ f₂ f₃ : ℝ} (conv₀ : 0 ≤ f₀-2*f₁+f₂) (conv₁ : 0 ≤ f₁-2*f₂+f₃) :
    Shellsort.JK.G3.triple (residue t l 0 j) (residue t l 1 j) (residue t l 2 j) f₀ f₁ f₂ f₃ ≤
      Shellsort.JK.G3.triple (1/3) (1/3) (1/3) f₀ f₁ f₂ f₃ :=
  Shellsort.JK.G3.complete_block_le (residue_unit ht l 0 j) (residue_unit ht l 1 j)
    (residue_unit ht l 2 j) (residue_all_sources t l j) conv₀ conv₁

/-- A genuine marked source has l trials, each of its two nonowners has l+1.
The target is its own or the next phase with equal probability. -/
def regularGain (l : ℕ) (t a b : ℝ) : ℝ :=
  ∑ j : Fin 3, (residue t l 0 j+residue t l 0 (color (j.val+2)))/2 *
    (a*(2/3-residue t (l+1) 1 j-residue t (l+1) 2 j) +
     b*(1/9-residue t (l+1) 1 j*residue t (l+1) 2 j))

def regularCubic (t : ℝ) (z : Eisen) : Eisen :=
  mulE (coeffE 1 1) (mulE (mulE (start t) (start t)) (cubeE z))

theorem regular_identity (l : ℕ) (t a b : ℝ) :
    regularGain l t a b = (3*a+b)/18*normE (powerE t l) +
      b/9*(B t*normE (powerE t l)-(regularCubic t (powerE t l)).x) := by
  unfold regularGain
  simp only [probability_closed,Fin.sum_univ_three,powerE]
  norm_num [color,rot,regularCubic,cubeE,coeffE,start,mulE,normE,B,tau]
  ring

private theorem start_evaluated (t : ℝ) : evaluated (start t)=A t := by
  apply Complex.ext <;> dsimp [evaluated,start,A,coeff] <;> ring

theorem regular_cubic_eval (l : ℕ) (t : ℝ) :
    (regularCubic t (powerE t l)).x = (coeff 1 1 * A t ^ (3*(l+1)-1)).re := by
  change (evaluated (regularCubic t (powerE t l))).re=_
  simp only [regularCubic,mul_eval,cube_eval,power_eval,start_evaluated,coeff_eval]
  rw [← pow_mul]
  congr 2
  rw [show 3*(l+1)-1=l*3+2 by omega,pow_add,pow_two]
  ring

theorem real_marked_block_pos {l : ℕ} {t a b : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (slope : 0<3*a+b) (atom : 0≤b) : 0 < regularGain l t a b := by
  have nb : ‖A t‖^2=B t := by simpa using phase_norm_sq t 1
  have root : 1+coeff 0 1=coeff 1 1 := by
    apply Complex.ext <;> dsimp [coeff] <;> norm_num
  have r0 : ‖1+coeff 0 1‖ ≤ 1 := by
    rw [root]
    have x := coeff_sq 1 1
    nlinarith [norm_nonneg (coeff 1 1)]
  have lower : 0<‖A t‖ := by nlinarith [(b_range ht).1,norm_nonneg (A t)]
  have upper : ‖A t‖≤1 := by nlinarith [(b_range ht).2,sq_nonneg (‖A t‖-1)]
  have p := Shellsort.JK.G3.complete_pivot_strict (L:=l+1) (by omega) (A:=A t)
    (ω:=coeff 0 1) r0 lower upper slope atom
  rw [root,nb,Nat.add_one_sub_one] at p
  rw [regular_identity,regular_cubic_eval,←norm_eval,power_eval,phase_norm_sq]
  rw [pow_succ] at p
  linarith

theorem both_marked_classes {k l : ℕ} (hk : 1≤k) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    0 < regularGain l t (1-2*Shellsort.JK.G3.lowerTail (3*k-2) k)
        (2*Shellsort.JK.G3.mass (3*k-2) (k-1)) ∧
    0 < regularGain l t (1-2*Shellsort.JK.G3.lowerTail (3*k-1) k)
        (2*Shellsort.JK.G3.mass (3*k-1) (k-1)) := by
  have slopes := Shellsort.JK.G3.full_block_slopes hk
  have atoms (n : ℕ) : 0 ≤ 2*Shellsort.JK.G3.mass n (k-1) := by
    unfold Shellsort.JK.G3.mass Shellsort.JK.G3.binWeight
    positivity
  constructor
  · exact real_marked_block_pos ht slopes.1 (atoms _)
  · exact real_marked_block_pos ht (by linarith [slopes.2,atoms (3*k-1)]) (atoms _)

end Shellsort.JK.ThreePhase
end

#print axioms Shellsort.JK.ThreePhase.real_marked_block_pos
#print axioms Shellsort.JK.ThreePhase.both_marked_classes
