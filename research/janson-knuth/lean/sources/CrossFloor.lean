import PhysicalVarianceRate
import Shellsort.F09CertificateAnalysis

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

/-- The block of frequencies between N and 2N, with N just above δ^(-1/2),
gives a square-root floor for the actual visit variance kernel. -/
theorem visit_kernel_floor {δ : ℝ} (hd : 0≤δ) :
    sqrt δ / (16*π^2*(1+sqrt δ)) ≤ W δ := by
  by_cases zero : δ=0
  · simpa [zero] using W_nonneg (x:=0) le_rfl
  let d := sqrt δ
  have dp : 0<d := sqrt_pos.mpr (lt_of_le_of_ne hd (Ne.symm zero))
  have d2 : d^2=δ := sq_sqrt hd
  let N := ⌊1/d⌋₊+1
  have np : 0<(N:ℝ) := by dsimp [N]; positivity
  have nL : 1≤(N:ℝ)*d := (div_le_iff₀ dp).mp (by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one (1/d)).le)
  have nH : (N:ℝ)*d≤1+d := by
    have f := Nat.floor_le (show 0≤1/d by positivity)
    have m := (le_div_iff₀ dp).mp f
    dsimp [N]; push_cast; linarith only [m]
  let a (k : ℕ) := 4*π^2*((k:ℝ)+1)^2*δ
  let Z (k : ℕ) := exp (-(a k))/((k:ℝ)+1)^2
  let E (k : ℕ) := weight k-Z k
  have exp_le (k : ℕ) : exp (-(a k))≤1 := exp_le_one_iff.mpr (by dsimp [a]; nlinarith only [show 0≤4*π^2*((k:ℝ)+1)^2*δ by positivity])
  have e0 (k : ℕ) : 0≤E k := sub_nonneg.mpr (div_le_div_of_nonneg_right (exp_le k) (sq_nonneg _))
  have sums : Summable Z := Summable.of_norm_bounded weight_sum.summable (fun k => by
    rw [norm_eq_abs,abs_of_nonneg (by dsimp [Z]; positivity : 0≤Z k)]
    exact sub_nonneg.mp (e0 k))
  have repr : W δ=(1/(2*π^2))*∑' k,E k := by
    dsimp only [E]
    rw [weight_sum.summable.tsum_sub sums,weight_sum.tsum_eq]
    have e (k : ℕ) : exp (-4*π^2*((k:ℝ)+1)^2*δ)/((k:ℝ)+1)^2 = Z k := by dsimp [Z,a]; congr 2; ring
    simp only [W,e]
    field_simp
    ring
  let S := Ico N (2*N)
  have bound (k : ℕ) (hk : k ∈ S) : 1/(8*(N:ℝ)^2) ≤ E k := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    have kl : (N:ℝ)≤k+1 := by exact_mod_cast (show N≤k+1 by omega)
    have kh : (k:ℝ)+1 ≤ 2*N := by exact_mod_cast (show k+1≤2*N by omega)
    have kpos : (0:ℝ)<k+1 := by positivity
    have big := nL.trans (mul_le_mul_of_nonneg_right kl dp.le)
    have big2 := mul_self_le_mul_self zero_le_one big
    have pg : (1:ℝ)≤4*π^2 := by nlinarith only [pi_gt_three,sq_nonneg (π-3)]
    have kb : 1≤((k:ℝ)+1)^2*δ := by rw [←d2]; nlinarith only [big2]
    have b : 1≤a k := by
      dsimp [a]
      nlinarith only [mul_le_mul pg kb zero_le_one (by positivity : 0≤4*π^2)]
    have ex : exp (-(a k))≤1/2 := by
      rw [exp_neg,←one_div]
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      linarith only [b,add_one_le_exp (a k)]
    change 1/(8*(N:ℝ)^2) ≤ 1/((k:ℝ)+1)^2-exp (-(a k))/((k:ℝ)+1)^2
    rw [←sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_self_le_mul_self kpos.le kh,mul_le_mul_of_nonneg_right ex (sq_nonneg (N:ℝ))]
  have total := (sum_le_sum bound).trans ((weight_sum.summable.sub sums).sum_le_tsum S (fun k _ => e0 k))
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*N-N=N by omega] at total
  rw [repr]
  change d/(16*π^2*(1+d)) ≤ _
  have h2 := mul_le_mul_of_nonneg_left total (by positivity : 0≤1/(2*π^2))
  apply le_trans _ h2
  field_simp
  nlinarith only [nH]

theorem cross_window_floor {lo hi lam s : ℝ} (lpos : 0<lo) (a : lo≤lam) (b : lam≤hi)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (sqrt lo / (16*π^2*(1+sqrt hi))) * sqrt s ≤ W (lam*s) := by
  have l0 := lpos.le.trans a
  have h0 := l0.trans b
  have ls : 0≤lam*s := mul_nonneg l0 hs.1
  apply le_trans _ (visit_kernel_floor ls)
  rw [div_mul_eq_mul_div,←sqrt_mul lpos.le]
  apply div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (mul_le_mul_of_nonneg_right a hs.1))
    (by positivity) (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt (by
      calc
        lam*s ≤ lam*1 := mul_le_mul_of_nonneg_left hs.2 l0
        _ ≤ hi := by simpa using b)) 1) (by positivity))

end Shellsort.F09.Rate
end
