import RaggedRegularTransfer
import BinomialBaseSplit

noncomputable section
namespace Shellsort.JK
open Finset Spectrum IntegerWidth
open scoped BigOperators

/-- Exact identification of the physical marked width bill with the raw integer-slot score. -/
theorem physical_pivot_bill {n N g : ℕ} [NeZero g] (hc : (N+1).Coprime g) (i : Fin n) (t : ℝ) :
    (∑ ell ∈ Ico 1 g, physicalArcAtThreshold N g ell i t (bill (N+1) g ell))/g =
      countProduct (exponent N i) (fun _ => t) (fun v => pivotScore (physicalSlots hc v) (owner N i)) := by
  simp only [actual_arc_count_product,countProduct,pivotScore,phaseMean_div,prefix_mean_finset_sum]
  congr 1
  apply sum_congr rfl
  intro ell he
  congr 1
  funext z
  unfold bill
  rw [physical_slots_count hc ell (mem_Ico.mp he).2]

private theorem bitCount_bound {m : ℕ} (z : Fin m→Bool) : bitCount z≤m := by
  unfold bitCount
  calc _ ≤ ∑ _ : Fin m, 1 := sum_le_sum (fun i _ => by split <;> omega)
       _ = m := by simp

/-- At every marked position of every physical array, the normalized actual threshold
bill is bounded by the equal-source regular-grid model and explicit width error. -/
theorem actual_ragged_pivot {n N g : ℕ} [NeZero g] (hc : (N+1).Coprime g)
    (large : 6*(N+1)≤g) (i : Fin n) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    (∑ ell ∈ Ico 1 g, physicalArcAtThreshold N g ell i t (bill (N+1) g ell))/g ≤
    countProduct (fun _ : Fin (N+1) => n/(N+1)-1) (fun _ => t)
      (fun c => idealPivot hc c (owner N i)) + (N:ℝ)*(4+14*(N+1:ℕ))/g := by
  let b := n/(N+1)-1
  let F := fun v => pivotScore (physicalSlots hc v) (owner N i)
  obtain ⟨E,small,lengths⟩ := physical_base_extras (N:=N) i
  have exp_eq : exponent N i=fun s => E s+b := by
    funext s
    rw [lengths s,Nat.add_comm]
  rw [physical_pivot_bill hc i t]
  change countProduct (exponent N i) (fun _ => t) F ≤ _
  rw [exp_eq,product_binomial_split E (fun _ => b) t F]
  let w := fun s => bernoulliVectorWeight t (E s)
  let W := productWeight w
  have normW : ∑ z,W z=1 := productWeight_sum w (fun _ => bernoulliVectorWeight_sum t _)
  have Wpos : ∀ z,0≤W z := productWeight_nonneg w (fun _ => bernoulliVectorWeight_nonneg t ht _)
  let rhs := countProduct (fun _ : Fin (N+1) => b) (fun _ => t)
      (fun c => idealPivot hc c (owner N i))+(N:ℝ)*(4+14*(N+1:ℕ))/g
  change mean W _ ≤ rhs
  rw [←mean_const W normW rhs]
  apply phaseMean_mono W Wpos
  intro z
  have e := ragged_score_transfer hc large (owner N i) t ht (m:=b)
    (fun _ s => bitCount (z s)) (fun _ s => (bitCount_bound (z s)).trans (small s))
  simpa only [countProduct,rhs,F,Nat.add_comm] using e

end Shellsort.JK
