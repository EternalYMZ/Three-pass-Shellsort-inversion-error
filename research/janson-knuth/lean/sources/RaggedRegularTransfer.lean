import GridCoordinateTransfer

noncomputable section
namespace Shellsort.JK
open Finset IntegerWidth Real MeasureTheory
open scoped BigOperators

def gridError {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) : ℝ := gridBase g i-(i.val:ℝ)*g/h

def idealCoordinates {h g : ℕ} [NeZero h] (hc : h.Coprime g) (c : Fin h→ℕ) (s : Fin h) : ℝ :=
  regularPoint ((gridSourceEquiv g hc).symm s) ((c s:ℝ)/g)

def baseDifference {h g : ℕ} [NeZero h] (hc : h.Coprime g) (c : Fin h→ℕ) (s o : Fin h) : ℝ :=
  let u := (gridSourceEquiv g hc).symm
  ((u s).val:ℝ)/h-((u o).val:ℝ)/h+((c s:ℝ)-c o)/g

def physicalCorrection {h g : ℕ} [NeZero h] (hc : h.Coprime g) (E : Fin h→ℕ) (s o : Fin h) : ℝ :=
  let u := (gridSourceEquiv g hc).symm
  (gridError g (u s)+(E s:ℝ)-(gridError g (u o)+E o))/g

theorem ideal_forward_distance {h g : ℕ} [NeZero h] (hc : h.Coprime g) (c : Fin h→ℕ) (s o : Fin h) :
    positiveFraction (idealCoordinates hc c s-idealCoordinates hc c o) = positiveFraction (baseDifference hc c s o) := by
  unfold idealCoordinates regularPoint
  rw [positiveFraction_fract_sub]
  congr 1
  dsimp [baseDifference]; ring

theorem actual_forward_distance {h g : ℕ} [NeZero h] [NeZero g] (hc : h.Coprime g)
    (c E : Fin h→ℕ) (s o : Fin h) :
    let X := physicalSlots hc (fun i => c i+E i)
    (distance (X o) (X s):ℝ)/g = positiveFraction (baseDifference hc c s o+physicalCorrection hc E s o) := by
  dsimp only
  rw [normalized_distance (NeZero.pos g)]
  simp only [physicalSlots,normalized_slot g _ (NeZero.pos g),positiveFraction_fract_sub]
  congr 1
  dsimp only [baseDifference,physicalCorrection,gridError]
  push_cast
  have gp : (g:ℝ)≠0 := by exact_mod_cast NeZero.ne g
  have hp : (h:ℝ)≠0 := by exact_mod_cast NeZero.ne h
  field_simp [gp,hp]
  ring

theorem physical_correction_bound {h g : ℕ} [NeZero h] (hc : h.Coprime g) (E : Fin h→ℕ)
    (e : ∀ s,E s≤2) (s o : Fin h) :
    |physicalCorrection hc E s o|≤3/(g:ℝ) := by
  let u := (gridSourceEquiv g hc).symm
  have a := gridBase_error g (u s)
  have b := gridBase_error g (u o)
  change |(gridError g (u s)+(E s:ℝ)-(gridError g (u o)+E o))/g| ≤ _
  rw [abs_div,show |(g:ℝ)|=(g:ℝ) from abs_of_nonneg (Nat.cast_nonneg g)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg g)
  apply abs_le.mpr
  dsimp [gridError]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,Nat.cast_nonneg (E s) (α:=ℝ),Nat.cast_nonneg (E o) (α:=ℝ),
    show (E s:ℝ)≤2 by exact_mod_cast e s,show (E o:ℝ)≤2 by exact_mod_cast e o]

def idealPivot {N g : ℕ} (hc : (N+1).Coprime g) (c : Fin (N+1)→ℕ) (o : Fin (N+1)) : ℝ :=
  let Y := idealCoordinates hc c
  ∫ p in Set.Ico (0:ℝ) 1, |(labelledArcCount Y (Y o) p:ℝ)-(⌊((N+1:ℕ):ℝ)*p⌋:ℝ)|

set_option maxHeartbeats 700000 in
/-- A true ragged, marked pivot score with up to two extra trials per source is
within an explicit error of its regular-grid, common-source counterpart. -/
theorem ragged_score_transfer {N g m : ℕ} (hc : (N+1).Coprime g) (large : 6*(N+1)≤g)
    (o : Fin (N+1)) (t : ℝ) (ht : t∈Set.Icc 0 1)
    (E : (Fin (N+1)→Fin m→Bool) → Fin (N+1)→ℕ) (small : ∀ z s,E z s≤2) :
    let _ : NeZero g := ⟨by omega⟩
    let W := productWeight (fun _ : Fin (N+1) => bernoulliVectorWeight t m)
    let c := fun (z : Fin (N+1)→Fin m→Bool) s => bitCount (z s)
    mean W (fun z => pivotScore (physicalSlots hc (fun s => c z s+E z s)) o)
       ≤ mean W (fun z => idealPivot hc (c z) o) + (N:ℝ)*(4+14*(N+1:ℕ))/g := by
  let _ : NeZero g := ⟨by omega⟩
  let w := bernoulliVectorWeight t m
  let W := productWeight (fun _ : Fin (N+1) => w)
  let c := fun (z : Fin (N+1)→Fin m→Bool) s => bitCount (z s)
  let X := fun z => physicalSlots hc (fun s => c z s+E z s)
  let Y := fun z => idealCoordinates hc (c z)
  let A := fun z (i : Fin N) => (distance (X z o) (X z (o.succAbove i)):ℝ)/g
  let B := fun z (i : Fin N) => positiveFraction (Y z (o.succAbove i)-Y z o)
  have hg : 0<g := by omega
  have normW := productWeight_sum (fun _ : Fin (N+1) => w) (fun _ => bernoulliVectorWeight_sum t m)
  have Wpos := productWeight_nonneg (fun _ : Fin (N+1) => w) (fun _ => bernoulliVectorWeight_nonneg t ht m)
  have one (z) : pivotScore (X z) o ≤ idealPivot hc (c z) o+(N:ℝ)/g+∑ i, |A z i-B z i| := by
    have a := discrete_width_rounding (Nat.succ_pos N) hg (distances (X z) o) (fun i => distance_bounds _ _)
    have b := abs_le.mp (widthLoss_lipschitz (h:=N+1) (A z) (B z))
    have eqA : pivotScore (X z) o = score (h:=N+1) g (distances (X z) o) := by simp [pivotScore,score,hits_eq_count]
    have eqB : idealPivot hc (c z) o=widthLoss (h:=N+1) (B z) :=
      labelled_pivot_width (Y z) (fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩) o
    rw [eqA,eqB]
    change |score (h:=N+1) g (distances (X z) o)-widthLoss (h:=N+1) (A z)| ≤ (N:ℝ)/g at a
    exact ((sub_le_iff_le_add.mp (abs_le.mp a).2).trans (add_le_add_right (sub_le_iff_le_add.mp b.2) _)).trans_eq (by ac_rfl)
  have err (i : Fin N) : mean W (fun z => |A z i-B z i|) ≤ (3+14*((N+1:ℕ):ℝ))/g := by
    let s := o.succAbove i
    let U := (gridSourceEquiv g hc).symm
    have diff (z) : A z i=positiveFraction (baseDifference hc (c z) s o+physicalCorrection hc (E z) s o) :=
      actual_forward_distance hc (c z) (E z) s o
    have base (z) : B z i=positiveFraction (baseDifference hc (c z) s o) := ideal_forward_distance hc (c z) s o
    simp_rw [diff,base]
    exact labelled_pair_transfer (Nat.succ_pos N) large t ht s o (U s) (U o) (Fin.succAbove_ne o i)
      (fun e => Fin.succAbove_ne o i (U.injective e)) (fun z => physicalCorrection hc (E z) s o)
      (fun z => physical_correction_bound hc (E z) (small z) s o)
  have total := phaseMean_mono W Wpos one
  simp only [mean_add,mean_const W normW,prefix_mean_finset_sum] at total
  have paid := sum_le_sum (s:=univ) (fun i _ => err i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at paid
  change mean W (fun z => pivotScore (X z) o)≤mean W (fun z => idealPivot hc (c z) o)+_
  apply total.trans
  calc _ ≤ mean W (fun z => idealPivot hc (c z) o)+(N:ℝ)/g+N*((3+14*((N+1:ℕ):ℝ))/g) := add_le_add (le_refl _) paid
       _ = _ := by ring

end Shellsort.JK
