import AbsKernel
import IndependentAbs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace Shellsort.F09.Stein
open MeasureTheory Set Filter
open scoped Topology

private abbrev half : Measure ℝ := volume.restrict (Ioi (0:ℝ))
private def G (t : ℝ) := Real.exp (-(1/2:ℝ)*t^2)
private def E (F : ℝ → ℝ) := ∫ t, G t*F t ∂half

def absConstant := Real.sqrt (2/Real.pi)
def errorConstant := absConstant * E (fun t => t^2)

private theorem gPos (t : ℝ) : 0≤G t := (Real.exp_pos _).le
private theorem aePos : ∀ᵐ t ∂half, 0≤t := (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => le_of_lt h)
private theorem mom (k : ℕ) : Integrable (fun t => G t*t^k) half := by
  have b := integrableOn_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num) (s:=(k:ℝ))
    (by have := Nat.cast_nonneg (α:=ℝ) k; linarith)
  change IntegrableOn (fun t : ℝ => G t*t^k) (Ioi (0:ℝ))
  simpa only [G, Real.rpow_natCast, mul_comm] using b
private theorem mass : absConstant * (∫ t, G t ∂half) = 1 := by
  change Real.sqrt (2/Real.pi) * (∫ t in Ioi (0:ℝ), Real.exp (-(1/2:ℝ)*t^2)) = 1
  rw [integral_gaussian_Ioi, Real.sqrt_div (by norm_num), Real.sqrt_div Real.pi_pos.le]
  have pi := Real.sqrt_pos.2 Real.pi_pos
  have two : 0<Real.sqrt 2 := by positivity
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
private theorem cn : 0≤absConstant := Real.sqrt_nonneg _
theorem errorConstant_nonneg : 0≤errorConstant := mul_nonneg cn (integral_nonneg fun t => mul_nonneg (gPos t) (sq_nonneg _))

/-- Integration by parts gives the exact absolute-test Stein factor. -/
theorem errorConstant_eq_one : errorConstant=1 := by
  have der (t : ℝ) : HasDerivAt (fun u : ℝ => u*G u) (G t-G t*t^2) t := by
    have a : HasDerivAt (fun u : ℝ => -(1/2:ℝ)*u^2) (-t) t := by
      apply ((hasDerivAt_pow 2 t).const_mul (-(1/2:ℝ))).congr_deriv
      norm_num
      ring
    apply ((hasDerivAt_id' t).mul a.exp).congr_deriv
    unfold G
    ring
  have gi : Integrable G half := by simpa using mom 0
  have inte : Integrable (fun t => G t-G t*t^2) half := gi.sub (mom 2)
  have lim : Tendsto (fun t => t*G t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ => t*Real.exp (-t)) atTop (𝓝 0) by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_nonneg ht (gPos t)
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤t)]
  have z := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => der t) inte lim
  change (∫ t, G t-G t*t^2 ∂half) = 0-0*G 0 at z
  rw [integral_sub gi (mom 2)] at z
  change absConstant*(∫ t, G t*t^2 ∂half)=1
  rw [show (∫ t, G t*t^2 ∂half)=(∫ t, G t ∂half) by linarith]
  exact mass

private theorem kernelIntegrable (x : ℝ) : Integrable (fun t => G t*kernel t x) half := by
  apply (mom 0).mono'
  · apply Continuous.aestronglyMeasurable
    by_cases h : 0≤x <;> simp only [kernel, h, ite_true, ite_false, G] <;> fun_prop
  · filter_upwards [aePos] with t ht
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gPos t)] using
      mul_le_mul_of_nonneg_left (kernel_abs ht x) (gPos t)

private theorem slopeIntegrable (x : ℝ) : Integrable (fun t => G t*slopeKernel t x) half := by
  apply (mom 1).mono'
  · apply Continuous.aestronglyMeasurable
    unfold G slopeKernel
    fun_prop
  · filter_upwards [aePos] with t ht
    have p := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (abs_nonneg x))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gPos t), slopeKernel, abs_mul,abs_neg,
      abs_of_nonneg ht, abs_of_pos (Real.exp_pos _), pow_one]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr p)]) (gPos _)

private theorem baseIntegral (a : ℝ) (ha : 0≤a) :
    (∫ t, G t*((-t-a)*Real.exp (-t*a)) ∂half) = -1 := by
  let F t := Real.exp (-(1/2:ℝ)*t^2-t*a)
  have fder t : HasDerivAt F (G t*((-t-a)*Real.exp (-t*a))) t := by
    have d : HasDerivAt (fun u : ℝ => -(1/2:ℝ)*u^2-u*a) (-t-a) t := by
      apply (((hasDerivAt_pow 2 t).const_mul (-(1/2:ℝ))).sub ((hasDerivAt_id' t).mul_const a)).congr_deriv
      norm_num
      ring
    apply d.exp.congr_deriv
    have ex : Real.exp (-(1/2:ℝ)*t^2-t*a) = G t*Real.exp (-t*a) := by
      unfold G
      rw [← Real.exp_add]
      congr 1
      ring
    change Real.exp (-(1/2:ℝ)*t^2-t*a)*(-t-a) = _
    rw [ex]
    ring
  have gi : Integrable G half := by simpa using mom 0
  have int : Integrable (fun t => G t*((-t-a)*Real.exp (-t*a))) half := by
    apply ((mom 1).add (gi.mul_const a)).mono'
    · apply Continuous.aestronglyMeasurable; unfold G; fun_prop
    · filter_upwards [aePos] with t ht
      have pos := Real.exp_pos (-t*a)
      have le : Real.exp (-t*a)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gPos _), abs_of_nonpos (by linarith : -t-a≤0),
        abs_of_pos pos, Pi.add_apply, pow_one]
      nlinarith only [mul_nonneg (mul_nonneg (gPos t) (add_nonneg ht ha)) (sub_nonneg.mpr le)]
  have lim : Tendsto F atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    · exact Eventually.of_forall (fun t => (Real.exp_pos _).le)
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (by linarith : 0≤t) ha, mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤t)]
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => fder t) int lim

private theorem steinIdentity (x : ℝ) :
    absConstant*E (fun t => slopeKernel t x) - x*(absConstant*E (fun t => kernel t x)) = |x|-absConstant := by
  have eq t : G t*slopeKernel t x - x*(G t*kernel t x) =
      G t*((-t-|x|)*Real.exp (-t*|x|))+|x| * G t := by
    by_cases p : 0≤x
    · simp only [slopeKernel,kernel,p,ite_true,abs_of_nonneg p]; ring
    · simp only [slopeKernel,kernel,p,ite_false,abs_of_neg (lt_of_not_ge p),neg_mul_neg]; ring
  have gi : Integrable G half := by simpa using mom 0
  have int := (slopeIntegrable x).sub ((kernelIntegrable x).const_mul x)
  have same : (fun t => G t*slopeKernel t x-x*(G t*kernel t x)) =
      (fun t => G t*((-t-|x|)*Real.exp (-t*|x|))+|x| * G t) := funext eq
  change Integrable (fun t => G t*slopeKernel t x-x*(G t*kernel t x)) half at int
  rw [same] at int
  have base : Integrable (fun t => G t*((-t-|x|)*Real.exp (-t*|x|))) half := by
    convert int.sub (gi.const_mul |x|) using 1
    ext t; simp
  have id := congrArg (fun f : ℝ → ℝ => ∫ t, f t ∂half) same
  rw [integral_sub (slopeIntegrable x) ((kernelIntegrable x).const_mul x),
    integral_add base (gi.const_mul |x|), integral_const_mul, integral_const_mul,
    baseIntegral _ (abs_nonneg x)] at id
  dsimp only [E]
  linarith only [congrArg (fun z => absConstant*z) id, congrArg (fun z => |x| * z) mass]

private def Fbar (x : ℝ) := absConstant*E (fun t => kernel t x)
private def Dbar (x : ℝ) := absConstant*E (fun t => slopeKernel t x)

private theorem dominated (f : ℝ → ℝ) (int : Integrable f half) (b : ℝ)
    (point : ∀ t, 0≤t → |f t|≤b*(G t*t^2)) : |∫ t, f t ∂half| ≤ b*E (fun t => t^2) := by
  calc _ ≤ ∫ t, |f t| ∂half := abs_integral_le_integral_abs
       _ ≤ ∫ t, b*(G t*t^2) ∂half := integral_mono_ae int.abs ((mom 2).const_mul b)
         (aePos.mono fun t h => point t h)
       _ = _ := integral_const_mul _ _

private theorem normalLip (x y : ℝ) : |Dbar x-Dbar y|≤errorConstant*|x-y| := by
  unfold Dbar E
  rw [← mul_sub,abs_mul,abs_of_nonneg cn, ← integral_sub (slopeIntegrable x) (slopeIntegrable y)]
  have bound := dominated (fun t => G t*slopeKernel t x-G t*slopeKernel t y)
    ((slopeIntegrable x).sub (slopeIntegrable y)) |x-y| (fun t ht => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (gPos _)]
      linarith only [mul_le_mul_of_nonneg_left (slope_lip ht x y) (gPos t)])
  exact (mul_le_mul_of_nonneg_left bound cn).trans_eq (by dsimp [errorConstant]; ring)

private theorem normalTaylor (x a : ℝ) :
    |Fbar (x+a)-Fbar x-a*Dbar x|≤errorConstant*a^2 := by
  unfold Fbar Dbar
  rw [show a*(absConstant*E (fun t => slopeKernel t x)) = absConstant*(a*E (fun t => slopeKernel t x)) by ring,
    ← mul_sub, ← mul_sub, abs_mul,abs_of_nonneg cn]
  dsimp only [E]
  have rest : Integrable (fun t => G t*kernel t (x+a)-G t*kernel t x) half := (kernelIntegrable (x+a)).sub (kernelIntegrable x)
  rw [← integral_const_mul a, ← integral_sub (kernelIntegrable (x+a)) (kernelIntegrable x),
    ← integral_sub rest ((slopeIntegrable x).const_mul a)]
  have bound := dominated (fun t => G t*kernel t (x+a)-G t*kernel t x-a*(G t*slopeKernel t x))
    (((kernelIntegrable (x+a)).sub (kernelIntegrable x)).sub ((slopeIntegrable x).const_mul a)) (a^2)
    (fun t ht => by
      rw [show G t*kernel t (x+a)-G t*kernel t x-a*(G t*slopeKernel t x) =
        G t*(kernel t (x+a)-kernel t x-a*slopeKernel t x) by ring,
        abs_mul,abs_of_nonneg (gPos _)]
      linarith only [mul_le_mul_of_nonneg_left (kernel_taylor ht x a) (gPos t)])
  exact (mul_le_mul_of_nonneg_left bound cn).trans_eq (by dsimp [errorConstant]; ring)

/-- Quantitative absolute normal moment approximation for finite independent
centered variables. The reference is the exact absolute first moment of N(0,1). -/
theorem normal_abs_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (nw : ∀ i a, 0≤w i a) (wn : ∀ i, ∑ a, w i a=1)
    (center : ∀ i, mean (w i) (X i)=0) (unit : (∑ i, mean (w i) (fun a => X i a ^ 2))=1) :
    |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-Real.sqrt (2/Real.pi)| ≤
      (2*errorConstant)*∑ i, mean (w i) (fun a => |X i a|^3) :=
  normalized_abs_error w X nw wn center unit Fbar Dbar absConstant errorConstant errorConstant_nonneg
    steinIdentity normalLip normalTaylor

end Shellsort.F09.Stein
end
