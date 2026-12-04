import FourTail

noncomputable section
open Finset
open scoped BigOperators
namespace Shellsort.JK.ThreePhase

/-- The two long and two short singleton sources at the junction of the two
length blocks. The preceding and following source intervals have lengths
divisible by three. -/
def fourIndex (k a : ℕ) (ha : a<k) : Fin 4 ↪ Fin (3*k+1) where
  toFun i := ⟨3*a+i.val, by have := i.isLt; omega⟩
  inj' := by intro i j eq; apply Fin.ext; exact Nat.add_left_cancel (congrArg Fin.val eq)

theorem four_index_mod (k a : ℕ) (ha : a<k) (i : Fin 4) :
    color ((3*k+1)*(fourIndex k a ha i).val)=color i.val := by
  apply Fin.ext
  change ((3*k+1)*(3*a+i.val))%3=i.val%3
  rw [show (3*k+1)*(3*a+i.val)=3*(k*(3*a+i.val)+a)+i.val by ring]
  omega

theorem four_index_length {n k a : ℕ} (ha : a<k) (rem : n%(3*k+1)=3*a+2) (i : Fin 4) :
    physicalLength n (3*k+1) (fourIndex k a ha i).val = length (n/(3*k+1)) i.val := by
  unfold physicalLength sourceTrialLength length
  rw [rem]
  change (if 3*a+i.val<3*a+2 then _ else _) = n/(3*k+1)+(if i.val<2 then 1 else 0)
  by_cases h:i.val<2
  · simp [h,show 3*a+i.val<3*a+2 by omega]
  · simp [h,show ¬3*a+i.val<3*a+2 by omega]

/-- The actual nonowner atoms for four labelled original chains inside an
arbitrary (h,3) table, with an arbitrary score on their three hit bits. -/
def embeddedTest (n h : ℕ) (e : Fin 4 ↪ Fin h) (t : ℝ) (f : ℕ→ℝ) :=
  ∑ o : Fin 4, ∑ j : Fin 3,
    (let row := (e o).val
     let L := physicalLength n h row
     let π := residue t (L-1) (color (h*row))
     (L:ℝ)*(π j + π (color (j.val+2)))/2) *
    testCharge (fun v : Fin 3 =>
      let s := (e (o.succAbove v)).val
      residue t (physicalLength n h s) (color (h*s)) j) f

theorem embedded_four_eq {n k a : ℕ} (ha : a<k) (rem : n%(3*k+1)=3*a+2) (t : ℝ) (f : ℕ→ℝ) :
    embeddedTest n (3*k+1) (fourIndex k a ha) t f = actualFourTest (n/(3*k+1)) t f := by
  unfold embeddedTest actualFourTest
  simp only [four_index_mod,four_index_length ha rem]
  apply sum_congr rfl
  intro o _
  apply sum_congr rfl
  intro j _
  have e0 : color j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have e1 : color ((j.val+2)%3)=color (j.val+2) := by apply Fin.ext; simp [color]
  simp only [ownerWeight,ownerProbability,sourceProbability,e0,e1]

/-- Actual weighted residual group for all sufficiently long or short complete
blocks, provided the test obtained from the complementary groups has these
finite differences. The total weight here is the weight of these four rows. -/
theorem large_four_residual_strict {n k a : ℕ} (ha : a<k) (rem : n%(3*k+1)=3*a+2)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (f : ℕ→ℝ)
    {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 1) (hb : 0<delta2 f)
    (h3 : delta3 f = -s*delta2 f) (h1 : 0≤delta1 f+delta2 f*(1-s/2)) :
    embeddedTest n (3*k+1) (fourIndex k a ha) t f <
      (4*((n/(3*k+1):ℕ):ℝ)+2)*fairFourTest f := by
  rw [embedded_four_eq ha rem]
  exact four_slopes_strict _ ht f hs hb h3 h1

end Shellsort.JK.ThreePhase
end
