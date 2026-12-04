import PreliminaryPasses
import Shellsort.F09CertificateFunctions

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- Explicit uniform n^{-1/4} errors for the first two normalized counters
on a critical rectangle. The gcd is unrestricted. -/
theorem first_two_window {n h g : ℕ} (np : 0<n) (hp : 0<h) (gp : 0<g) (gh : g≤h)
    {A B U : ℝ} (ap : 0<A) (bp : 0<B) (up : 1≤U)
    (hi : A≤U) (lo : 1≤A*U) (blo : 1≤B*U)
    (he : (h:ℝ)=A*sqrt n) (ge : (g:ℝ)=B*sqrt (sqrt n)) :
    let v := sqrt (sqrt n)
    let scale := (n:ℝ)*sqrt n
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hp : ℝ))/scale -
        1/(4*A)| ≤ 1/(4*v) ∧
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g gp : ℝ))/scale -
        c*sqrt A/B| ≤ (3*U^2+U)/v := by
  dsimp only
  let s := sqrt (n:ℝ)
  let v := sqrt s
  have nr : 1≤(n:ℝ) := by exact_mod_cast np
  have sr : 1≤s := by simpa [s] using sqrt_le_sqrt nr
  have vr : 1≤v := by simpa [v] using sqrt_le_sqrt sr
  have sp : 0<s := by linarith
  have vp : 0<v := by linarith
  have vs : v^2=s := sq_sqrt sp.le
  have sn : s^2=(n:ℝ) := sq_sqrt (by positivity)
  have sap := sqrt_pos.mpr ap
  have sa := sq_sqrt ap.le
  have sh : sqrt (h:ℝ)=sqrt A*v := by rw [he,sqrt_mul ap.le]
  have uh : 1≤sqrt A*U := by
    have aux : 1≤A*U^2 := by nlinarith only [lo,mul_nonneg (sub_nonneg.mpr up) (mul_nonneg ap.le (by linarith : 0≤U))]
    have sq : (sqrt A*U)^2=A*U^2 := by rw [mul_pow,sa]
    by_contra! wrong
    have e := mul_pos (sub_pos.mpr wrong) (show 0<1+sqrt A*U by positivity)
    nlinarith only [e,aux,sq]
  have ab : A/B≤U^2 := (div_le_iff₀ bp).mpr (by
    nlinarith only [hi,mul_le_mul_of_nonneg_left blo (by linarith : 0≤U)])
  have c1 : c≤1 := by
    have t := sqrt_le_sqrt pi_lt_four.le
    norm_num at t
    unfold c
    linarith
  let H := (h:ℝ)/g
  let X := c*(s/sqrt h)
  have Hr : H=(A/B)*v := by
    change (h:ℝ)/g=A/B*v
    rw [he,ge]
    change A*s/(B*v)=_
    rw [← vs]
    field_simp
  have Xr : X=c*v/sqrt A := by
    dsimp only [X]
    rw [sh,←vs]
    field_simp
  have xhi : X≤U*v := by
    rw [Xr,div_le_iff₀ sap]
    nlinarith only [mul_le_mul_of_nonneg_left uh vp.le,mul_le_mul_of_nonneg_right c1 vp.le]
  have hhi : H≤U^2*v := by rw [Hr]; exact mul_le_mul_of_nonneg_right ab vp.le
  let M := uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hp : ℝ))
  let T := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g gp : ℝ))
  have ns : 0<(n:ℝ)*s := mul_pos (by linarith) sp
  have eq1 : 1/(4*A)*((n:ℝ)*s)=(n:ℝ)^2/(4*h) := by
    rw [he]
    change _=(n:ℝ)^2/(4*(A*s))
    field_simp
    nlinarith only [sn]
  have eq2 : c*sqrt A/B*((n:ℝ)*s)=n*(H*X) := by
    rw [Hr,Xr,←vs]
    field_simp
    nlinarith only [congrArg (fun z : ℝ => c*z) sa]
  have rewriteError (x k : ℝ) :
      |x/((n:ℝ)*s)-k|=|x-k*((n:ℝ)*s)|/((n:ℝ)*s) := by
    rw [←abs_of_pos ns,←abs_div, abs_of_pos ns,sub_div,mul_div_cancel_right₀ _ ns.ne']
  change |M/((n:ℝ)*s)-_|≤_ ∧ |T/((n:ℝ)*s)-_|≤_
  constructor
  · rw [rewriteError,eq1,div_le_iff₀ ns]
    apply (first_error n h hp).trans
    change (n:ℝ)/4≤1/(4*v)*((n:ℝ)*s)
    rw [←vs]
    field_simp
    linarith only [vr]
  · rw [rewriteError,eq2,div_le_iff₀ ns]
    apply (second_error n h g hp gp gh).trans
    change (n:ℝ)*(3*H+X)≤(3*U^2+U)/v*((n:ℝ)*s)
    have eq : (3*U^2+U)/v*((n:ℝ)*s)=n*((3*U^2+U)*v) := by rw [←vs]; field_simp
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith only [hhi,xhi]

end Shellsort.F09.Rate
end
