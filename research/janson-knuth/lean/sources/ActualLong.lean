import TailIntegral
import TailTables

noncomputable section
namespace Shellsort.JK.Tail
open Set Shellsort.JK.Truncation

/-- Long arrays in the 83-pair catalogue. The only physical inputs are the
specified real cell lower bounds and the decaying high-clock tail. -/
theorem actual_long_from_cell_heights {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) {a k : ℝ} (ha : 4≤a) (hk : 194/5≤k) (q : Profile)
    (member : ((h,g),q) ∈ Tables.assignments)
    (cells : ∀ (i : ℕ) (hi : i<q.heights.length), ∀ t ∈ Icc (knot a i) (knot a (i+1)),
      (q.heights[i]:ℝ) ≤ (Tables.scale:ℝ)*Abel.signedProfile n h g t)
    (tail : ∀ t ∈ Icc (knot a 512) (1/2),
      (q.high:ℝ)*Real.exp (-k*(clock a t-1/4)) ≤ (Tables.scale:ℝ)*Abel.signedProfile n h g t) :
    Certified.actualCost n h g < (n:ℝ)*psi h g := by
  have pass := (List.all_eq_true.mp Tables.all_assigned_pass) _ member
  have integral := q.half_integral_pos pass ha hk
    (fun t => (Tables.scale:ℝ)*Abel.signedProfile n h g t)
    (continuous_const.mul (Abel.signedProfile_continuous n h g)) cells tail
  rw [intervalIntegral.integral_const_mul,actual_half hn hh hg hc] at integral
  have divpos := pos_of_mul_pos_right integral (Nat.cast_nonneg _)
  have denominator : (0:ℝ)<(n:ℝ)*g := by positivity
  apply sub_pos.mp
  simpa only [zero_mul] using (lt_div_iff₀ denominator).mp divpos

end Shellsort.JK.Tail
end
