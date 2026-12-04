import G3ExternalFour

noncomputable section
namespace Shellsort.JK.ThreePhase

/-- Common-rotation extraction for any finite full-block experiment.
The future test can depend arbitrarily on the remaining data and target. -/
theorem rotate_expectation {Ω β : Type*} [Fintype Ω] (rot : Fin 3 → Ω ≃ Ω)
    (w : Ω → ℝ) (core : Ω → β) (target : Ω → Fin 3)
    (hw : ∀ d s, w (rot d s) = w s) (hc : ∀ d s, core (rot d s) = core s)
    (hj : ∀ d s, target (rot d s) = target s+d) (F : β → Fin 3 → ℝ) :
    (∑ s, w s*F (core s) (target s)) =
       ∑ s, w s*((∑ j : Fin 3, F (core s) j)/3) := by
  classical
  have row (d : Fin 3) : (∑ s, w s*F (core s) (target s+d)) =
      ∑ s, w s*F (core s) (target s) := calc
    _ = ∑ s, w (rot d s)*F (core (rot d s)) (target (rot d s)) := by
      simp only [hw,hc,hj]
    _ = _ := (rot d).sum_comp (fun s => w s*F (core s) (target s))
  have orbit (s : Ω) : (∑ d : Fin 3, F (core s) (target s+d)) = ∑ j : Fin 3, F (core s) j :=
    Fintype.sum_equiv (Equiv.addLeft (target s)) _ _ (fun _ => rfl)
  have add : (∑ d : Fin 3, ∑ s, w s*F (core s) (target s+d)) =
       3*(∑ s, w s*F (core s) (target s)) := by simp only [row]; simp
  rw [Finset.sum_comm] at add
  simp_rw [←Finset.mul_sum,orbit] at add
  calc
    _ = (∑ s, w s*(∑ j : Fin 3, F (core s) j))/3 := by linarith
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      ring

def averageTargets (F : Fin 3 → ℕ → ℝ) (n : ℕ) := (∑ j : Fin 3, F j n)/3

/-- An unmarked complete block has exactly the same count kernel at every
target, including for nonconvex continuations. -/
theorem unmarked_target_independent (l : ℕ) (t : ℝ) (j : Fin 3) (f : ℕ → ℝ) (n : ℕ) :
    Shellsort.JK.G3.triple (residue t l 0 j) (residue t l 1 j) (residue t l 2 j)
      (f n) (f (n+1)) (f (n+2)) (f (n+3)) =
    Shellsort.JK.G3.triple (residue t l 0 0) (residue t l 1 0) (residue t l 2 0)
      (f n) (f (n+1)) (f (n+2)) (f (n+3)) := by
  simp only [probability_closed]
  fin_cases j <;> norm_num [rot,Shellsort.JK.G3.triple,Shellsort.JK.G3.pair] <;> ring

/-- Kernel for one actual complete block. The two remaining sources start
one and two positions clockwise of the marked owner. -/
def markedOperator (l : ℕ) (t : ℝ) (o j : Fin 3) (f : ℕ → ℝ) (n : ℕ) :=
  (residue t l o j + residue t l o (color (j.val+2)))/2 *
    Shellsort.JK.G3.pair (residue t (l+1) (color (o.val+1)) j)
      (residue t (l+1) (color (o.val+2)) j) (f n) (f (n+1)) (f (n+2))

def targetDifference (j o : Fin 3) := color (j.val+3-o.val)

theorem marked_operator_shift (l : ℕ) (t : ℝ) (o j : Fin 3) (f : ℕ → ℝ) (n : ℕ) :
    markedOperator l t o j f n = markedOperator l t 0 (targetDifference j o) f n := by
  unfold markedOperator
  simp only [probability_closed]
  fin_cases o <;> fin_cases j <;> norm_num [targetDifference,color,rot]

/-- Averaging actual owner choices frees the direction of every external test,
even when that test depends on the number of hits already counted. -/
theorem average_three_marked (l : ℕ) (t : ℝ) (F : Fin 3 → ℕ → ℝ) (n : ℕ) :
    (∑ o : Fin 3, ∑ j : Fin 3, markedOperator l t o j (F j) n) =
       3 * ∑ j : Fin 3, markedOperator l t 0 j (averageTargets F) n := by
  calc
    _ = ∑ o : Fin 3, ∑ j : Fin 3,
        markedOperator l t 0 (targetDifference j o) (F j) n :=
      Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl
        (fun j _ => marked_operator_shift l t o j (F j) n))
    _ = _ := by
      simp only [Fin.sum_univ_three]
      norm_num [targetDifference,color,markedOperator,averageTargets,Fin.sum_univ_three,Shellsort.JK.G3.pair]
      ring

theorem fair_minus_marked (l : ℕ) (t : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    Shellsort.JK.G3.pair (1/3) (1/3) (f n) (f (n+1)) (f (n+2)) -
      (∑ j : Fin 3, markedOperator l t 0 j f n) =
    regularGain l t (f (n+1)-f n) (f n-2*f (n+1)+f (n+2)) := by
  unfold regularGain markedOperator
  simp only [probability_closed,Fin.sum_univ_three]
  norm_num [color,rot,Shellsort.JK.G3.pair]
  ring

end Shellsort.JK.ThreePhase
end

#print axioms Shellsort.JK.ThreePhase.rotate_expectation
#print axioms Shellsort.JK.ThreePhase.unmarked_target_independent
#print axioms Shellsort.JK.ThreePhase.average_three_marked
#print axioms Shellsort.JK.ThreePhase.fair_minus_marked
