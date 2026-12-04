import Shellsort.F09CertificateFunctions

noncomputable section
namespace Shellsort.F09.Rate
open Real

theorem geometric_clock {n d H G : ℕ} (np : 0<n) (_dp : 0<d) (_hp : 0<H) (gp : 0<G)
    {A B : ℝ} (ap : 0<A) (bp : 0<B) (he : ((d*H:ℕ):ℝ)=A*sqrt n)
    (ge : ((d*G:ℕ):ℝ)=B*sqrt (sqrt n)) :
    (n:ℝ)/(d*H:ℕ)/(G:ℝ)^2=(d:ℝ)^2/(A*B^2) := by
  have v := sq_sqrt (sqrt_nonneg (n:ℝ))
  have s := sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have g := congrArg (fun z : ℝ => z^2) ge
  simp only [Nat.cast_mul,mul_pow,v] at g
  rw [he]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => sqrt n*z) g,congrArg (fun z : ℝ => B^2*z) s]

/-- For an active first gap, the physical floor clock is at least half of
the geometric clock. This also handles the shortest legal arrays. -/
theorem rectangle_clock {n d H G : ℕ} (dp : 0<d) (hp : 0<H) (gp : 0<G) (hn : d*H≤n)
    {A B U : ℝ} (ap : 0<A) (bp : 0<B) (up : 1≤U)
    (al : 1≤A*U) (bl : 1≤B*U) (au : A≤U) (bu : B≤U)
    (he : ((d*H:ℕ):ℝ)=A*sqrt n) (ge : ((d*G:ℕ):ℝ)=B*sqrt (sqrt n)) :
    1/(2*U^3)≤((n/(d*H):ℕ):ℝ)/G^2 ∧
      ((n/(d*H)+1:ℕ):ℝ)/(G:ℝ)^2≤(d:ℝ)^2*U^3+1 := by
  let h := d*H
  let m := n/h
  have nh : 0<h := Nat.mul_pos dp hp
  have nz : 0<n := nh.trans_le hn
  have ur : 0<U := by linarith
  have dr : (1:ℝ)≤d := by exact_mod_cast dp
  have gr : (1:ℝ)≤G := by exact_mod_cast gp
  have hr : 0<(h:ℝ) := by exact_mod_cast nh
  have mr : (1:ℝ)≤m := by exact_mod_cast (Nat.div_pos hn nh)
  have decomp : (n%h:ℕ)+(h:ℝ)*(m:ℝ)=(n:ℝ) := by exact_mod_cast Nat.mod_add_div n h
  have rem : ((n%h:ℕ):ℝ)≤h := by exact_mod_cast (Nat.mod_lt n nh).le
  have qlo : (m:ℝ)≤n/h := (le_div_iff₀ hr).mpr (by nlinarith only [decomp,Nat.cast_nonneg (α:=ℝ) (n%h)])
  have qhi : (n:ℝ)/h≤2*m := (div_le_iff₀ hr).mpr (by nlinarith only [rem,decomp,mul_le_mul_of_nonneg_right mr hr.le])
  have clock := geometric_clock nz dp hp gp ap bp he ge
  change (n:ℝ)/h/(G:ℝ)^2=_ at clock
  have uu : A*B^2≤U^3 := by
    calc A*B^2 ≤ U*U^2 := mul_le_mul au (pow_le_pow_left₀ bp.le bu 2) (sq_nonneg _) ur.le
         _ = U^3 := by ring
  have ll : 1≤(A*B^2)*U^3 := by
    have t := mul_le_mul al (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) bl 2) (by norm_num) (by positivity)
    nlinarith only [t]
  have lower : 1/U^3≤(d:ℝ)^2/(A*B^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [uu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) dr 2) (pow_nonneg ur.le 3)]
  have upper : (d:ℝ)^2/(A*B^2)≤(d:ℝ)^2*U^3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg (d:ℝ))]
  rw [←clock] at lower upper
  change 1/(2*U^3)≤(m:ℝ)/G^2 ∧ ((m+1:ℕ):ℝ)/(G:ℝ)^2≤_
  constructor
  · have e := lower.trans (div_le_div_of_nonneg_right qhi (sq_nonneg (G:ℝ)))
    linarith only [e,show 1/(2*U^3)=1/U^3/2 by ring,show 2*(m:ℝ)/G^2=2*((m:ℝ)/G^2) by ring]
  · push_cast
    rw [add_div]
    apply add_le_add ((div_le_div_of_nonneg_right qlo (sq_nonneg _)).trans upper)
    apply (div_le_one (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) gr 2]

end Shellsort.F09.Rate
end
