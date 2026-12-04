import PhysicalSlots
import PivotWidthArea
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace Shellsort.JK
open Finset MeasureTheory Spacing IntegerWidth
open scoped BigOperators

/-- Normalized width score for labelled clockwise distances, with the regular floor. -/
def widthLoss {h : ℕ} (d : Fin (h-1)→ℝ) : ℝ :=
  ∫ p in Set.Ico (0:ℝ) 1, |(∑ i,step (d i) p)-(⌊(h:ℝ)*p⌋:ℝ)|

private theorem step_interval (a b : ℝ) :
    (fun x => |step a x - step b x|) = (Set.Ico (min a b) (max a b)).indicator (fun _ => (1:ℝ)) := by
  funext x
  by_cases A : a≤x <;> by_cases B : b≤x <;> simp [step,Set.indicator,Set.mem_Ico,A,B,min_le_iff,lt_of_not_ge,not_lt.mpr]

private theorem step_integrable (a b : ℝ) : Integrable (fun x => |step a x-step b x|) := by
  rw [step_interval]
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

private theorem step_area (a b : ℝ) : (∫ x, |step a x-step b x|)=|a-b| := by
  rw [step_interval,integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (min_le_max (a:=a) (b:=b)),smul_eq_mul,mul_one]
  rcases le_total a b with e|e
  · rw [min_eq_left e,max_eq_right e,abs_of_nonpos (sub_nonpos.mpr e)]; ring
  · rw [min_eq_right e,max_eq_left e,abs_of_nonneg (sub_nonneg.mpr e)]

private theorem score_integrable {h : ℕ} (d : Fin (h-1)→ℝ) :
    IntegrableOn (fun p => |(∑ i,step (d i) p)-(⌊(h:ℝ)*p⌋:ℝ)|) (Set.Ico (0:ℝ) 1) := by
  have st (i : Fin (h-1)) : Measurable (step (d i)) := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have s : Measurable (fun x => ∑ i,step (d i) x) := Finset.measurable_sum _ (fun i _ => st i)
  have f : Measurable (fun x : ℝ => (⌊(h:ℝ)*x⌋:ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (measurable_const.mul measurable_id').floor
  have meas : Measurable (fun x => |(∑ i,step (d i) x)-(⌊(h:ℝ)*x⌋:ℝ)|) := continuous_abs.measurable.comp (s.sub f)
  apply (integrableOn_const (C:=2*(h:ℝ)) (by simp : volume (Set.Ico (0:ℝ) 1)≠⊤)).mono' meas.aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Ico).mono
  intro x hx
  have s0 : 0≤∑ i,step (d i) x := sum_nonneg (fun i _ => by dsimp [step]; split <;> norm_num)
  have s1 : (∑ i,step (d i) x) ≤ h := by
    have e := sum_le_sum (s:=univ) (fun (i : Fin (h-1)) _ => (show step (d i) x ≤ 1 by dsimp [step]; split <;> norm_num))
    simpa using e.trans (show (∑ _ : Fin (h-1), (1:ℝ))≤h by simp)
  have l0 : (0:ℝ)≤(⌊(h:ℝ)*x⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg h) hx.1)
  have l1 := (Int.floor_le ((h:ℝ)*x)).trans (mul_le_of_le_one_right (Nat.cast_nonneg h) hx.2.le)
  rw [Real.norm_eq_abs,abs_abs,abs_le]
  constructor <;> linarith only [s0,s1,l0,l1,Nat.cast_nonneg h (α:=ℝ)]

/-- Moving the labelled distances changes the integrated score by at most
their total movement, including when two nonpivot labels exchange order. -/
theorem widthLoss_lipschitz {h : ℕ} (d e : Fin (h-1)→ℝ) :
    |widthLoss d-widthLoss e| ≤ ∑ i, |d i-e i| := by
  let I := Set.Ico (0:ℝ) 1
  let f := fun (D : Fin (h-1)→ℝ) (p : ℝ) => |(∑ i,step (D i) p)-(⌊(h:ℝ)*p⌋:ℝ)|
  have each (p : ℝ) : |f d p-f e p|≤∑ i, |step (d i) p-step (e i) p| := by
    apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_cancel_right,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have int (D) : IntegrableOn (f D) I := score_integrable D
  have err : Integrable (fun x => ∑ i,|step (d i) x-step (e i) x|) :=
    integrable_finsetSum _ (fun i _ => step_integrable _ _)
  change |(∫ p in I,f d p)-(∫ p in I,f e p)|≤_
  rw [←integral_sub (int d) (int e)]
  calc
    _ ≤ ∫ p in I, |f d p-f e p| := abs_integral_le_integral_abs
    _ ≤ ∫ p in I, ∑ i, |step (d i) p-step (e i) p| := integral_mono ((int d).sub (int e)).abs err.integrableOn each
    _ ≤ ∫ p, ∑ i, |step (d i) p-step (e i) p| := setIntegral_le_integral err (Filter.Eventually.of_forall fun _ => sum_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := by rw [integral_finsetSum _ (fun i _ => step_integrable _ _)]; simp only [step_area]

/-- The discrete physical width score differs from its normalized continuous
width integral by at most one lattice cell per nonpivot source. -/
theorem discrete_width_rounding {h g : ℕ} (hh : 0<h) (hg : 0<g)
    (d : Fin (h-1)→ℕ) (bounds : ∀ i,d i∈Icc 1 g) :
    |IntegerWidth.score g d-widthLoss (fun i => (d i:ℝ)/g)| ≤ ((h-1:ℕ):ℝ)/g := by
  let D := fun i => (ordered d i:ℝ)/g
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have mono : Monotone D := fun i j le => div_le_div_of_nonneg_right (by exact_mod_cast Tuple.monotone_sort d le) gp.le
  have bounded (i) : D i∈Set.Icc 0 1 :=
    ⟨by dsimp [D]; positivity,(div_le_one gp).mpr (by exact_mod_cast (mem_Icc.mp (bounds (Tuple.sort d i))).2)⟩
  have matchD (x : ℝ) : (∑ i,step (D i) x) = ∑ i,step ((d i:ℝ)/g) x :=
    Equiv.sum_comp (Tuple.sort d) (fun i => step ((d i:ℝ)/g) x)
  have area := pivot_width_area hh D mono bounded
  simp_rw [matchD] at area
  change widthLoss (fun i => (d i:ℝ)/g)=∑ i,|D i-regularDistance h i| at area
  rw [area,score_eq_ordered_distances hh hg d bounds,sum_div,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (i : Fin (h-1)) :
      abs (|(ordered d i:ℝ)-(target h g i:ℝ)|/g - |D i-regularDistance h i|) ≤ 1/(g:ℝ) := by
    let y := (g:ℝ)*(i.val+1)/h
    have tp := target_real_ceil (g:=g) hh i
    have lo : y≤target h g i := by rw [tp]; exact Nat.le_ceil y
    have hi : (target h g i:ℝ)≤y+1 := by rw [tp]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have q : y=(g:ℝ)*regularDistance h i := by dsimp [y,regularDistance]; ring
    have diff : |(ordered d i:ℝ)-(target h g i:ℝ)|/g = |D i-(target h g i:ℝ)/g| := by
      dsimp only [D]
      rw [←sub_div,abs_div,abs_of_pos gp]
    rw [diff]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [show D i-(target h g i:ℝ)/g-(D i-regularDistance h i)= -( (target h g i:ℝ)/g-regularDistance h i) by ring,abs_neg]
    rw [q,mul_comm] at lo hi
    have non : regularDistance h i ≤ (target h g i:ℝ)/g := (le_div_iff₀ gp).mpr lo
    rw [abs_of_nonneg (sub_nonneg.mpr non),sub_le_iff_le_add,div_le_iff₀ gp]
    have one : (1/(g:ℝ))*g=1 := by field_simp
    linarith only [hi,one]
  exact (sum_le_sum (fun i _ => each i)).trans_eq (by simp [div_eq_mul_inv])

end Shellsort.JK
