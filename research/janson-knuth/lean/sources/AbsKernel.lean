import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
namespace Shellsort.F09.Stein
open Set Filter
open scoped Topology

def kernel (t x : ℝ) := if 0≤x then Real.exp (-t*x)-1 else 1-Real.exp (t*x)
def slopeKernel (t x : ℝ) := -t*Real.exp (-t*|x|)

private theorem exp_lip_pos {t x y : ℝ} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) :
    |Real.exp (-t*x)-Real.exp (-t*y)| ≤ t*|x-y| := by
  wlog h : x≤y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this hy hx (by linarith)
  have pw := mul_nonneg ht (sub_nonneg.mpr h)
  have mono : Real.exp (-t*y) ≤ Real.exp (-t*x) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr mono),abs_of_nonpos (sub_nonpos.mpr h)]
  have e : Real.exp (-t*y) = Real.exp (-t*x)*Real.exp (-(t*(y-x))) := by rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have ub : Real.exp (-t*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ht hx])
  have inc : 0≤1-Real.exp (-(t*(y-x))) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith only [Real.add_one_le_exp (-(t*(y-x))), mul_nonneg (sub_nonneg.mpr ub) inc]

theorem slope_lip {t : ℝ} (ht : 0≤t) (x y : ℝ) :
    |slopeKernel t x-slopeKernel t y|≤t^2*|x-y| := by
  unfold slopeKernel
  rw [← mul_sub, abs_mul,abs_neg,abs_of_nonneg ht]
  have q := exp_lip_pos ht (abs_nonneg x) (abs_nonneg y)
  have v := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) ht
  calc _ ≤ t*(t*|x-y|) := mul_le_mul_of_nonneg_left (q.trans v) ht
       _ = _ := by ring

private theorem posDer (t x : ℝ) :
    HasDerivAt (fun u => Real.exp (-t*u)-1) (-t*Real.exp (-t*x)) x := by
  convert (((hasDerivAt_id x).const_mul (-t)).exp.sub_const 1) using 1 <;> simp [mul_comm]
private theorem negDer (t x : ℝ) :
    HasDerivAt (fun u => 1-Real.exp (t*u)) (-t*Real.exp (t*x)) x := by
  convert (((hasDerivAt_id x).const_mul t).exp.const_sub 1) using 1 <;> simp [mul_comm]

theorem kernel_der (t x : ℝ) : HasDerivAt (kernel t) (slopeKernel t x) x := by
  rcases lt_trichotomy x 0 with neg | rfl | pos
  · rw [slopeKernel, abs_of_neg neg, neg_mul_neg]
    apply (negDer t x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds neg] with y hy
    simp [kernel, hy.not_ge]
  · have left : HasDerivWithinAt (kernel t) (-t) (Iic 0) 0 := by
      apply (show HasDerivAt (fun u => 1-Real.exp (t*u)) (-t) 0 by simpa using negDer t 0).hasDerivWithinAt.congr
      · intro x hx
        change x≤0 at hx
        rcases eq_or_lt_of_le hx with rfl | h
        · simp [kernel]
        · simp [kernel,h.not_ge]
      · simp [kernel]
    have right : HasDerivWithinAt (kernel t) (-t) (Ici 0) 0 := by
      apply (show HasDerivAt (fun u => Real.exp (-t*u)-1) (-t) 0 by simpa using posDer t 0).hasDerivWithinAt.congr
      · intro x hx; simp [kernel, show 0≤x from hx]
      · simp [kernel]
    simpa [slopeKernel, Iic_union_Ici] using left.union right
  · rw [slopeKernel, abs_of_pos pos]
    apply (posDer t x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds pos] with y hy
    simp [kernel,hy.le]

theorem kernel_taylor {t : ℝ} (ht : 0≤t) (x a : ℝ) :
    |kernel t (x+a)-kernel t x-a*slopeKernel t x|≤t^2*a^2 := by
  let F (u : ℝ) := kernel t (x+u*a)
  let D (u : ℝ) := a*slopeKernel t (x+u*a)
  have hd u : HasDerivAt F (D u) u := by
    convert (kernel_der t (x+u*a)).comp u (((hasDerivAt_id u).mul_const a).const_add x) using 1 <;> simp [F,D,mul_comm,Function.comp_def]
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  simp [F,D] at e
  rw [← e, ← mul_sub, abs_mul]
  have h := slope_lip ht (x+u*a) x
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hu.1] at h
  have b := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have r := mul_nonneg (sub_nonneg.mpr hu.2.le) (mul_nonneg (sq_nonneg t) (sq_nonneg a))
  nlinarith only [b,r,sq_abs a, congrArg (fun z : ℝ => t^2*u*z) (sq_abs a)]

theorem kernel_abs {t : ℝ} (ht : 0≤t) (x : ℝ) : |kernel t x|≤1 := by
  by_cases h : 0≤x
  · simp only [kernel, h, ite_true]
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-t*x)], by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht h)); rw [neg_mul]; linarith⟩
  · simp only [kernel, h, ite_false]
    have p := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (by linarith : x≤0))
    exact abs_le.mpr ⟨by linarith, by linarith [Real.exp_pos (t*x)]⟩

end Shellsort.F09.Stein
end
