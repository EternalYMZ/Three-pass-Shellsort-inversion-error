import NormalAbs

noncomputable section
namespace Shellsort.F09.Stein
open Finset
open scoped BigOperators

private theorem mean_div {α : Type*} [Fintype α] (w f : α → ℝ) (c : ℝ) :
    mean w (fun a => f a/c) = mean w f/c := by
  simp only [mean,Finset.sum_div, mul_div_assoc]

/-- No array-size restriction and no homogeneity of the summands. -/
theorem normal_abs_variance {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (nw : ∀ i a, 0≤w i a) (wn : ∀ i, ∑ a, w i a=1)
    (center : ∀ i, mean (w i) (X i)=0) {V : ℝ} (var : (∑ i, mean (w i) (fun a => X i a ^ 2))=V)
    (p : 0<V) :
    |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)*Real.sqrt V| ≤
      (2*errorConstant)*(∑ i, mean (w i) (fun a => |X i a|^3))/V := by
  let s := Real.sqrt V
  let Z i (a : β i) := X i a/s
  have sp : 0<s := Real.sqrt_pos.2 p
  have sq : s^2=V := Real.sq_sqrt p.le
  have z0 i : mean (w i) (Z i)=0 := by dsimp [Z]; rw [mean_div, center,zero_div]
  have z1 : (∑ i, mean (w i) (fun a => Z i a^2))=1 := by
    simp only [Z,div_pow,mean_div,← Finset.sum_div,var,sq,div_self p.ne']
  have e := normal_abs_unit w Z nw wn z0 z1
  simp only [Z,← Finset.sum_div, abs_div, abs_of_pos sp, div_pow, mean_div] at e
  rw [show s^3=V*s by rw [pow_succ, sq]] at e
  have r : |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)*s|/s =
      |mean (productWeight w) (fun x => |∑ i, X i (x i)|)/s -Real.sqrt (2/Real.pi)| := by
    rw [show |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)*s|/s =
      |(mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)*s)/s| by
        rw [abs_div,abs_of_pos sp]]
    congr 1
    field_simp
  change |_ - _*s| ≤ _
  apply (div_le_div_iff_of_pos_right sp).mp
  rw [r]
  convert e using 1
  ring

theorem normal_abs_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (nw : ∀ i a, 0≤w i a) (wn : ∀ i, ∑ a, w i a=1)
    (zero : (∑ i, mean (w i) (fun a => X i a ^ 2))=0) :
    mean (productWeight w) (fun x => |∑ i, X i (x i)|) = 0 := by
  have non i : 0≤mean (w i) (fun a => X i a ^ 2) := sum_nonneg (fun a _ => mul_nonneg (nw i a) (sq_nonneg _))
  have each i : mean (w i) (fun a => |X i a|) = 0 := by
    have s := (sum_eq_zero_iff_of_nonneg (fun j _ => non j)).mp zero i (mem_univ _)
    have h := absMean_sq_le_second (w i) (X i) (nw i) (wn i)
    change _≤mean (w i) (fun a => X i a^2) at h
    nlinarith only [s,h,sq_nonneg (mean (w i) (fun a => |X i a|))]
  apply le_antisymm _ (sum_nonneg (fun x _ => mul_nonneg (productWeight_nonneg w nw x) (abs_nonneg _)))
  have le := Shellsort.F09Second.mean_mono' (productWeight_nonneg w nw)
    (fun x => abs_sum_le_sum_abs (fun i => X i (x i)) univ)
  rw [mean_sum] at le
  simp_rw [productWeight_mean_coordinate w (fun i a => |X i a|) wn, each] at le
  simpa [mean] using le

/-- For bounded centered summands the approximation costs a constant times their
largest possible magnitude, even when the variance degenerates. -/
theorem normal_abs_bounded {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (nw : ∀ i a, 0≤w i a) (wn : ∀ i, ∑ a, w i a=1)
    (center : ∀ i, mean (w i) (X i)=0) {V : ℝ} (var : (∑ i, mean (w i) (fun a => X i a ^ 2))=V)
    {B : ℝ} (nn : 0≤B) (cap : ∀ i a, |X i a|≤B) :
    |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)*Real.sqrt V| ≤
      (2*errorConstant)*B := by
  have vn : 0≤V := by rw [← var]; exact sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (nw i a) (sq_nonneg _)
  rcases eq_or_lt_of_le vn with z | v
  · have e := normal_abs_zero w X nw wn (var.trans z.symm)
    rw [← z, e]
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) errorConstant_nonneg) nn
  have tr := normal_abs_variance w X nw wn center var v
  have third : (∑ i, mean (w i) (fun a => |X i a|^3)) ≤ B*V := by
    rw [← var, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold mean
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    change w i a * |X i a|^3 ≤ B*(w i a*X i a^2)
    rw [show |X i a|^3=|X i a|^2*|X i a| by ring, sq_abs]
    nlinarith only [mul_nonneg (nw i a) (mul_nonneg (sq_nonneg (X i a)) (sub_nonneg.mpr (cap i a)))]
  apply tr.trans ((div_le_iff₀ v).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left third (mul_nonneg (by norm_num : (0:ℝ)≤2) errorConstant_nonneg)]

end Shellsort.F09.Stein
end
