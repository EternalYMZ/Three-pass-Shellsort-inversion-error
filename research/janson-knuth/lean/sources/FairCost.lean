import GroupedOutcome
import G3Fair

noncomputable section
namespace Shellsort.JK.ThreePhase.Grouping

/-- Add d independent uniform-colour trials to the current count. -/
def fair : ℕ → Test → Test
  | 0, f => f
  | d+1, f => step (1/3) (fair d f)

theorem step_fair (p : ℝ) (d : ℕ) (f : Test) :
    step p (fair d f) = fair d (step p f) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fair,step_comm,ih,fair]

theorem fair_succ_right (d : ℕ) (f : Test) : fair (d+1) f = fair d (step (1/3) f) :=
  step_fair _ _ _

theorem fair_add (a b : ℕ) (f : Test) : fair (a+b) f = fair a (fair b f) := by
  induction a with
  | zero => simp [fair]
  | succ a ih => rw [Nat.succ_add,fair,fair,ih]

theorem fair_eq_trials (d : ℕ) (f : Test) (x : ℕ) :
    fair d f x = trialExpectation (List.replicate d (1/3)) (fun j => f (x+j)) := by
  induction d generalizing f with
  | zero => simp [fair,trialExpectation]
  | succ d ih =>
    rw [fair_succ_right,ih,List.replicate_succ,trialExpectation]
    rfl

theorem fair_charge (d h x : ℕ) :
    fair d (charge h) x = Shellsort.JK.G3.absoluteCost d (h/3) x := by
  rw [fair_eq_trials, Shellsort.JK.G3.absoluteCost_matches_trials]
  congr 1
  funext j
  simp [charge, add_comm]

theorem full_const {α : Type*} (l : List α) (f : Test) :
    full (fun _ : α => (1:ℝ)/3) l f = fair l.length f := by
  induction l with
  | nil => rfl
  | cons a s ih => simp only [full,List.length_cons,fair,ih]

theorem fair_charge_reference (h : ℕ) : fair (h-1) (charge h) 0 = referenceArc h 3 1 := by
  have law := full_expectation (fun _ : Unit => (1:ℝ)/3)
    (fun _ : Fin (h-1) => ()) (charge h) 0
  rw [full_const,List.length_ofFn] at law
  unfold referenceArc
  change _ = mean (productWeight fun _ : Fin (h-1) => bernoulliWeight ((1:ℝ)/3))
    (fun z => |(bitCount z : ℝ)-((h*1/3:ℕ):ℝ)|)
  simpa only [charge,Nat.zero_add,Nat.mul_one] using law

end Shellsort.JK.ThreePhase.Grouping
end
