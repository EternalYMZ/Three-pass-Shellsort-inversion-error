import TailProfile
import ActualBands

noncomputable section
namespace Shellsort.JK.Tail
open MeasureTheory Set Shellsort.JK.Truncation

/-- The unique time on the increasing half of the clock at height j/2048. -/
def knot (a : ℝ) (j : ℕ) : ℝ := (1-Real.sqrt (1-4*j/(2048*a)))/2

theorem knot_zero (a : ℝ) : knot a 0 = 0 := by simp [knot]

theorem knot_mono {a : ℝ} (ha : 4≤a) {i j : ℕ} (h : i≤j) : knot a i ≤ knot a j := by
  have e : 4*(i:ℝ)/(2048*a) ≤ 4*(j:ℝ)/(2048*a) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 4 h) (by positivity)
  unfold knot
  linarith only [Real.sqrt_le_sqrt (sub_le_sub_left e 1)]

theorem knot_clock {a : ℝ} (ha : 4≤a) {j : ℕ} (hj : j≤512) :
    0≤knot a j ∧ knot a j≤1/2 ∧ clock a (knot a j)=(j:ℝ)/2048 := by
  have ap : 0<a := by linarith
  have jr : (j:ℝ)≤512 := by exact_mod_cast hj
  have nonneg : 0≤1-4*j/(2048*a) := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity : (0:ℝ)<2048*a)).mpr (by linarith))
  have sq := Real.sq_sqrt nonneg
  refine ⟨?_,?_,?_⟩
  · simpa only [knot_zero] using knot_mono ha (Nat.zero_le j)
  · unfold knot
    linarith only [Real.sqrt_nonneg (1-4*j/(2048*a))]
  · unfold knot clock
    have H := congrArg (fun z : ℝ => a*z) sq
    field_simp [ap.ne'] at H ⊢
    nlinarith only [H]

private theorem cell_integral {a : ℝ} (ha : 4≤a) {j : ℕ} (hj : j+1≤512)
    (q : ℤ) (F : ℝ → ℝ) (cf : Continuous F)
    (height : ∀ t ∈ Icc (knot a j) (knot a (j+1)), (q:ℝ)≤F t) :
    (cellPrice q:ℝ) ≤ (1500*2048)*a*(∫ t in knot a j..knot a (j+1), F t) := by
  have l := knot_clock ha (le_trans (Nat.le_succ j) hj)
  have u := knot_clock ha hj
  have mono := knot_mono ha (Nat.le_succ j)
  have jr : (j:ℝ)+1≤512 := by exact_mod_cast hj
  have low : clock a (knot a (j+1))≤1/4 := by rw [u.2.2]; push_cast; linarith
  obtain ⟨lower,upper⟩ := low_width_bounds ha l.1 mono u.2.1 low
  rw [l.2.2,u.2.2] at lower upper
  push_cast at lower upper
  have calcInt : (knot a (j+1)-knot a j)*(q:ℝ) ≤ ∫ t in knot a j..knot a (j+1), F t := by
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      (intervalIntegral.integral_mono_on (μ:=volume) mono (f:=fun _ : ℝ => (q:ℝ)) (g:=F)
      intervalIntegrable_const (cf.intervalIntegrable _ _) height)
  have ap : 0≤a := by linarith
  have mult := mul_le_mul_of_nonneg_left calcInt ap
  by_cases good : 0 ≤ q
  · have pr : (0:ℝ)≤q := by exact_mod_cast good
    have bound := mul_le_mul_of_nonneg_right lower pr
    simp only [cellPrice,ite_eq_left good,Int.cast_mul,Int.cast_ofNat]
    nlinarith only [bound,mult]
  · have pr : (q:ℝ)≤0 := by exact_mod_cast (le_of_not_ge good)
    have bound := mul_le_mul_of_nonpos_right upper pr
    simp only [cellPrice,ite_eq_right good,Int.cast_mul,Int.cast_ofNat]
    nlinarith only [bound,mult]

theorem prefix_integral {a : ℝ} (ha : 4≤a) (qs : List ℤ) (j : ℕ)
    (size : j+qs.length≤512) (F : ℝ → ℝ) (cf : Continuous F)
    (height : ∀ (i : ℕ) (hi : i<qs.length), ∀ t ∈ Icc (knot a (j+i)) (knot a (j+i+1)),
      (qs[i]:ℝ)≤F t) :
    (listPrice qs:ℝ) ≤ (1500*2048)*a*(∫ t in knot a j..knot a (j+qs.length), F t) := by
  induction qs generalizing j with
  | nil => simp [listPrice]
  | cons q qs ih =>
    simp only [List.length_cons] at size
    have head := cell_integral ha (j:=j) (by omega)
      q F cf (by
        intro t ht
        exact height 0 (by simp) t (by simpa only [Nat.add_zero] using ht))
    have rest := ih (j+1) (by omega) (by
      intro i hi t ht
      exact height (i+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi) t
        (by simpa only [show j+1+i=j+(i+1) by omega] using ht))
    have stop : j+(q::qs).length=j+1+qs.length := by simp only [List.length_cons]; omega
    have ab := cf.intervalIntegrable (μ:=volume) (knot a j) (knot a (j+1))
    have bc := cf.intervalIntegrable (μ:=volume) (knot a (j+1)) (knot a (j+1+qs.length))
    rw [stop,← intervalIntegral.integral_add_adjacent_intervals ab bc,mul_add]
    simpa only [listPrice,List.map_cons,List.sum_cons,Int.cast_add] using add_le_add head rest

/-- Conditional only on pointwise cell heights and a high-clock exponential
envelope. The numerical sign and the whole unbounded integral are discharged here. -/
theorem Profile.half_integral_pos (p : Profile) (pass : p.passes=true)
    {a k : ℝ} (ha : 4≤a) (hk : 194/5≤k) (F : ℝ → ℝ) (cf : Continuous F)
    (cells : ∀ (i : ℕ) (hi : i<p.heights.length), ∀ t ∈ Icc (knot a i) (knot a (i+1)),
      (p.heights[i]:ℝ)≤F t)
    (tail : ∀ t ∈ Icc (knot a 512) (1/2), (p.high:ℝ)*Real.exp (-k*(clock a t-1/4))≤F t) :
    0 < ∫ t in (0:ℝ)..(1/2), F t := by
  obtain ⟨len,hiNon,positive⟩ := p.of_pass pass
  have lo := prefix_integral ha p.heights 0 (by omega) F cf (by simpa using cells)
  rw [Nat.zero_add,len,knot_zero] at lo
  let z := knot a 512
  have zrange := knot_clock (a:=a) ha (le_refl 512)
  have cut : clock a z=1/4 := by dsimp only [z]; rw [zrange.2.2]; norm_num
  have expMass := upper_tail_mass ha hk zrange.2.1 cut
  let E := fun t => Real.exp (-k*(clock a t-1/4))
  have ce : Continuous E := by dsimp [E,clock]; fun_prop
  have point := intervalIntegral.integral_mono_on (μ:=volume) zrange.2.1
    (f:=fun t => (p.high:ℝ)*E t) (g:=F)
    ((continuous_const.mul ce).intervalIntegrable _ _) (cf.intervalIntegrable _ _) tail
  rw [intervalIntegral.integral_const_mul] at point
  have hi : (p.high:ℝ)≤0 := by exact_mod_cast hiNon
  have neg := mul_le_mul_of_nonpos_left expMass hi
  have hiScale := mul_le_mul_of_nonneg_left point (show 0≤a by linarith)
  change a * (∫ t in z..(1/2), E t) ≤ 9/250 at expMass
  change (p.high:ℝ)*(9/250)≤(p.high:ℝ)*(a*(∫ t in z..(1/2), E t)) at neg
  change a*((p.high:ℝ)*(∫ t in z..(1/2), E t)) ≤ a*(∫ t in z..(1/2), F t) at hiScale
  have high : (p.high:ℝ)*(9/250) ≤ a*(∫ t in z..(1/2), F t) := by
    linarith only [neg,hiScale,mul_left_comm a (p.high:ℝ) (∫ t in z..(1/2), E t)]
  have total : (0:ℝ)<(listPrice p.heights:ℝ)+(54*2048)*(p.high:ℝ) := by
    unfold Profile.score at positive
    exact_mod_cast positive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 z) (cf.intervalIntegrable z (1/2))]
  apply pos_of_mul_pos_right (a:=(1500*2048)*a) _ (by positivity)
  dsimp only [z] at high ⊢
  nlinarith only [total,lo,high]

/-- Integrating the actual reflected threshold cost on just one half
preserves its exact normalization. -/
theorem actual_half {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g) (hc : h.Coprime g) :
    (∫ t in (0:ℝ)..(1/2), Abel.signedProfile n h g t) =
       (n*psi h g-Certified.actualCost n h g)/((n:ℝ)*g) := by
  let F := Abel.signedProfile n h g
  have cf : Continuous F := Abel.signedProfile_continuous n h g
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable 0 (1/2)) (cf.intervalIntegrable (1/2) 1)
  have reflected := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1/2) F 1
  have rev (t : ℝ) : F (1-t)=F t := Abel.signedProfile_reflect _ _ _ _
  simp only [rev,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] at reflected
  have full := Abel.signedProfile_integral hn hh hg hc
  change (∫ t in (0:ℝ)..1, F t)=_ at full
  change (∫ t in (0:ℝ)..(1/2), F t)=_
  rw [← split,← reflected] at full
  linarith only [full, mul_div_assoc (2:ℝ) ((n:ℝ)*psi h g-Certified.actualCost n h g) ((n:ℝ)*g)]

end Shellsort.JK.Tail
end
