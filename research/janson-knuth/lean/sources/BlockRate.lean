import PhaseRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real Set
open scoped BigOperators

private theorem heat_unit {g m : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : ℕ) :
    heat g m t k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact (exp_pos _).le
  · apply exp_le_one_iff.mpr
    unfold v
    have z : 0≤4*π^2*((k:ℝ)+1)^2*((m:ℝ)/g^2*(t*(1-t))) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))
    linarith

/-- Uniform in the heat clock, the threshold, the width, and both physical
trial lengths. The tail bound uses the telescoping reciprocals starting at g. -/
theorem series_error {g m : ℕ} (hg : 0<g) (long : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc 0 1) :
    |(∑' k, a k*phaseHeatCoeff g (m+long.toNat) t k/((k:ℝ)+1)^2)-
      (∑' k, a k*heat g m t k/((k:ℝ)+1)^2)| ≤ (9*π^2+1)/g := by
  let Q := phaseHeatCoeff g (m+long.toNat) t
  let V := heat g m t
  let X := fun k : ℕ => a k*Q k/((k:ℝ)+1)^2
  let Y := fun k : ℕ => a k*V k/((k:ℝ)+1)^2
  let E := fun k : ℕ => |X k-Y k|
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have summ (Z : ℕ → ℝ) (hz : ∀ k, Z k ∈ Set.Icc 0 1) : Summable (fun k : ℕ => a k*Z k/((k:ℝ)+1)^2) :=
    Summable.of_norm_bounded phase_weight_summable fun k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (ha k).1 (hz k).1) (sq_nonneg _))]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa using mul_le_mul (ha k).2 (hz k).2 (hz k).1 zero_le_one
  have hX : Summable X := summ Q (fun k => phaseHeatCoeff_unit _ _ _ ht k)
  have hY : Summable Y := summ V (heat_unit ht)
  have eq (k : ℕ) : E k = a k*|Q k-V k|/((k:ℝ)+1)^2 := by
    dsimp [E,X,Y]
    rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_nonneg (ha k).1,abs_of_nonneg (sq_nonneg ((k:ℝ)+1))]
  have eBound (k : ℕ) :
      E k ≤ 1/((k:ℝ)+1)^2 ∧ E k ≤ 9*π^2/(g:ℝ)^2 := by
    have mode := mode_error (m:=m) hg long ht k
    change |Q k-V k| ≤ _ at mode
    have coef : a k*|Q k-V k| ≤ |Q k-V k| := (mul_le_mul_of_nonneg_right (ha k).2 (abs_nonneg _)).trans_eq (one_mul _)
    rw [eq]
    constructor
    · exact div_le_div_of_nonneg_right ((coef.trans mode).trans (min_le_left _ _)) (sq_nonneg _)
    · apply (div_le_iff₀ (by positivity)).mpr
      apply (coef.trans mode).trans ((min_le_right _ _).trans ?_)
      ring_nf; rfl
  have tail (N : ℕ) : ∑ k ∈ range N,E (g+k) ≤ 1/(g:ℝ)-1/((g:ℝ)+N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have up := (eBound (g+N)).1
      push_cast at up
      let z := (g:ℝ)+N
      have zp : 0<z := by dsimp [z]; positivity
      have step : 1/(z+1)^2 ≤ 1/z-1/(z+1) := by
        field_simp; nlinarith
      dsimp [z] at step
      rw [←add_assoc (g:ℝ)]
      linarith only [ih,up,step]
  have prefixBound (N : ℕ) : ∑ k ∈ range N,E k ≤ (9*π^2+1)/g := by
    have ext := sum_le_sum_of_subset_of_nonneg (f:=E) (range_mono (show N≤g+N by omega))
      (fun k _ _ => abs_nonneg _)
    apply ext.trans
    rw [sum_range_add]
    have head := sum_le_sum (s:=range g) (fun k _ => (eBound k).2)
    rw [sum_const,card_range,nsmul_eq_mul] at head
    have simpHead : (g:ℝ)*(9*π^2/g^2)=9*π^2/g := by field_simp
    rw [simpHead] at head
    rw [add_div]
    linarith only [head,tail N,show 0≤1/((g:ℝ)+N) by positivity]
  change |(∑' k,X k)-(∑' k,Y k)| ≤ _
  rw [←hX.tsum_sub hY]
  apply (norm_tsum_le_tsum_norm (hX.sub hY).norm).trans
  exact Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) prefixBound

private theorem commuted (g m : ℕ) (t x : ℝ) :
    (∑' k : ℕ,sin (π*((k:ℝ)+1)*x)^2*heat g m t k/((k:ℝ)+1)^2) =
      ∑' k : ℕ, exp (-4*π^2*((k:ℝ)+1)^2*((m:ℝ)/g^2*v t))*sin (π*((k:ℝ)+1)*x)^2/((k:ℝ)+1)^2 := by
  congr 1; funext k; dsimp [heat]; ring

theorem arc_block_error {g m : ℕ} (h o ell y : ℕ) (hg : 0<g) (hc : h.Coprime g)
    (hl : ell≤g) (long : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |fullArcTrace h g o ell y (m+long.toNat) t / g-V ((m:ℝ)/g^2*v t) ((ell:ℝ)/g)| ≤
      (2/π^2)*((9*π^2+1)/g) := by
  let x := (ell:ℝ)/g
  let a := fun k : ℕ => sin (π*((k:ℝ)+1)*x)^2
  have coeff := series_error (m:=m) hg long ht a (fun k => ⟨sq_nonneg _,sin_sq_le_one _⟩)
  rw [physical_arc_variance_fourier _ _ _ _ _ _ _ hg hc hl]
  unfold V
  rw [←commuted g m t x]
  change |(x*(1-x)-2/π^2*(∑' k : ℕ, a k*phaseHeatCoeff g (m+long.toNat) t k/((k:ℝ)+1)^2))-
    (x*(1-x)-2/π^2*(∑' k : ℕ,a k*heat g m t k/((k:ℝ)+1)^2))| ≤ _
  rw [sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2/π^2),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left coeff (by positivity)

theorem visit_block_error {g m : ℕ} (h j start : ℕ) (hg : 0<g) (hc : h.Coprime g)
    (hj : j<g) (long : Bool) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |(∑ s : Fin g, centeredSecond (bernoulliVectorWeight t (m+long.toNat))
       (fun x => (sourcePrefixCount h g j (start+s.val) (bitCount x):ℝ)))/g-
      ((m:ℝ)/g^2*v t+W ((m:ℝ)/g^2*v t))| ≤
      1/(g:ℝ)^2+1/(2*π^2)*((9*π^2+1)/g) := by
  have coeff := series_error (m:=m) hg long ht (fun _ => (1:ℝ)) (fun _ => by simp)
  simp only [one_mul] at coeff
  let A := ∑' k : ℕ, phaseHeatCoeff g (m+long.toNat) t k/((k:ℝ)+1)^2
  let B := ∑' k : ℕ, heat g m t k/((k:ℝ)+1)^2
  have extra : ((long.toNat:ℕ):ℝ)*v t/g^2 ≤ 1/(g:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold v
    cases long <;> simp; nlinarith [sq_nonneg (t-1/2)]
  have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have nn : 0≤((long.toNat:ℕ):ℝ)*v t/g^2 := by positivity
  rw [source_block_visit_variance_fourier h g j start (m+long.toNat) t hg hc hj]
  have eq : ((m+long.toNat:ℕ):ℝ)/g^2*v t+1/12-1/(2*π^2)*A-
      ((m:ℝ)/g^2*v t+W ((m:ℝ)/g^2*v t)) =
      ((long.toNat:ℕ):ℝ)*v t/g^2-1/(2*π^2)*(A-B) := by
    dsimp only [W,B,heat]; push_cast; ring
  rw [eq]
  calc
    _ ≤ |((long.toNat:ℕ):ℝ)*v t/g^2|+|1/(2*π^2)*(A-B)| := abs_sub .. 
    _ ≤ _ := by rw [abs_of_nonneg nn,abs_mul,abs_of_nonneg (by positivity : 0≤1/(2*π^2))]
                exact add_le_add extra (mul_le_mul_of_nonneg_left coeff (by positivity))

end Shellsort.F09.Rate
end
