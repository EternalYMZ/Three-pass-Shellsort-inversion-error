import PhysicalSpectrum
import PhysicalCriterion
import ActualBands

noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Shellsort.JK.Certified Shellsort.JK.Abel
open scoped BigOperators
variable {g : ℕ} [NeZero g] {n N : ℕ}

abbrev Cuts (n N g : ℕ) := Fin n → ℕ → Finset (Frequency N g)

def bill (h g ell j : ℕ) : ℝ := |(j:ℝ)-((h*ell/g:ℕ):ℝ)|

def averageArcs (n g : ℕ) (F : Fin n → ℕ → ℝ) : ℝ :=
  (∑ i, ∑ ell ∈ (range g).erase 0, F i ell)/((n:ℝ)*g)

def partialCost (K : Cuts n N g) (t : ℝ) : ℝ :=
  averageArcs n g fun i ell => partialArc (K i ell) ell i (bill (N+1) g ell) t

def tailCost (K : Cuts n N g) (t : ℝ) : ℝ :=
  averageArcs n g fun i ell => tailArc (K i ell) ell i (bill (N+1) g ell) t

omit [NeZero g] in
private theorem abs_average (F G H : Fin n → ℕ → ℝ)
    (bound : ∀ i ell, |F i ell-G i ell|≤H i ell) :
    |averageArcs n g F-averageArcs n g G|≤averageArcs n g H := by
  unfold averageArcs
  rw [←sub_div,abs_div,abs_of_nonneg (show 0≤(n:ℝ)*g by positivity),←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ i : Fin n, |(∑ ell ∈ (range g).erase 0, F i ell)-(∑ ell ∈ (range g).erase 0, G i ell)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun ell _ => bound i ell))

theorem actual_threshold_as_arcs (n N g : ℕ) (t : ℝ) :
    thresholdCost n (N+1) g t=averageArcs n g
      (fun i ell => physicalArcAtThreshold N g ell i t (bill (N+1) g ell)) := by
  unfold thresholdCost averageArcs
  congr 1
  exact sum_congr rfl (fun i _ => slotThreshold_sourceArcs N g i t)

theorem actual_threshold_error (K : Cuts n N g) (t : ℝ) :
    |thresholdCost n (N+1) g t-partialCost K t|≤tailCost K t := by
  rw [actual_threshold_as_arcs]
  apply abs_average
  intro i ell
  exact physical_arc_error (K i ell) ell i (bill (N+1) g ell) t

theorem tail_reflect (K : Cuts n N g) (t : ℝ) : tailCost K (1-t)=tailCost K t := by
  unfold tailCost averageArcs tailArc
  simp only [sub_sub_cancel]
  rw [show -(1-t)*t= -t*(1-t) by ring]

/-- A signed profile keeping the prescribed labelled modes of each slot and width. -/
def partialProfile (K : Cuts n N g) (t : ℝ) : ℝ :=
  2*psi (N+1) g/g-(partialCost K t+partialCost K (1-t))/2

/-- For every actual length, every positive pair of gaps, and every chosen
truncation, the same explicit error controls the reflected physical profile.
No density bound, asymptotic source law or mode cutoff is assumed. -/
theorem signed_profile_error (K : Cuts n N g) (t : ℝ) :
    |signedProfile n (N+1) g t-partialProfile K t|≤tailCost K t := by
  have d := abs_le.mp (actual_threshold_error K t)
  have e := abs_le.mp (actual_threshold_error K (1-t))
  rw [tail_reflect] at e
  unfold signedProfile partialProfile
  apply abs_le.mpr
  constructor <;> linarith [d.1,d.2,e.1,e.2]

theorem lower_signed_profile (K : Cuts n N g) (t : ℝ) :
    partialProfile K t-tailCost K t ≤ signedProfile n (N+1) g t := by
  have d := (abs_le.mp (signed_profile_error K t)).1
  linarith

end Shellsort.JK.Spectrum
end
