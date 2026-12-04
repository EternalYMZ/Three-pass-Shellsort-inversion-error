import FourGrouped
import FairCost

noncomputable section
open scoped BigOperators
namespace Shellsort.JK.ThreePhase.Grouping

theorem fair_three_test (f : Test) : fairFourTest f = fair 3 f 0 := by
  have eq := full_expectation (fun _ : Unit => (1:ℝ)/3) (fun _ : Fin 3 => ()) f 0
  rw [full_const,List.length_ofFn] at eq
  simpa only [Nat.zero_add,fairFourTest,testCharge] using eq.symm

theorem residual_test_is_fair (k : ℕ) :
    G3.absoluteCost (3*k-3) k = fair (3*k-3) (charge (3*k+1)) := by
  funext x
  rw [fair_charge]
  rw [show (3*k+1)/3=k by omega]

theorem fair_four_reference (k : ℕ) (hk : 1≤k) :
    fairFourTest (G3.absoluteCost (3*k-3) k) = referenceArc (3*k+1) 3 1 := by
  rw [fair_three_test,residual_test_is_fair,←fair_add]
  simpa only [show 3+(3*k-3)=3*k+1-1 by omega] using fair_charge_reference (3*k+1)

theorem marked_four_lt_reference (m k : ℕ) (hk : 1≤k) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (∑ j : Fin 3, marked (hit t j) (weight t j) (fourLabels m)
      (fair (3*k-3) (charge (3*k+1))) 0) < (4*(m:ℝ)+2)*referenceArc (3*k+1) 3 1 := by
  rw [←residual_test_is_fair,grouped_actual_four,←fair_four_reference k hk]
  exact fair_tail_four_strict m k hk ht

theorem marked_physical_four_lt_reference {n k : ℕ} (r2 : (n%(3*k+1))%3=2)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let h := 3*k+1
    (∑ j : Fin 3, marked (hit t j) (weight t j) (residual n h)
      (fair (h-4) (charge h)) 0) <
      (4*((n/h:ℕ):ℝ)+2)*referenceArc h 3 1 := by
  dsimp only
  have hc : Nat.Coprime (3*k+1) 3 := by
    change (3*k+1).gcd 3=1
    rw [Nat.gcd_comm,Nat.gcd_rec,show (3*k+1)%3=1 by omega]
    decide
  have cases := residual_explicit n (3*k+1) (by omega) hc
  dsimp only at cases
  rw [ite_eq_left (show (3*k+1)%3=1 by omega)] at cases
  have rows : residual n (3*k+1)=fourLabels (n/(3*k+1)) := cases.2.2 r2
  have hk : 1≤k := by
    by_contra! e
    have zero:k=0 := by omega
    simp [zero] at r2
    omega
  rw [rows,show 3*k+1-4=3*k-3 by omega]
  exact marked_four_lt_reference _ _ hk ht

end Shellsort.JK.ThreePhase.Grouping
end
