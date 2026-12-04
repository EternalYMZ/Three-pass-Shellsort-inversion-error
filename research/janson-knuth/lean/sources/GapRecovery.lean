import Shellsort.CriticalGapApproximation

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- One-sided quantitative integer recovery. Rounding both factors upward keeps
the geometric heat clock below the target clock. -/
theorem upper_gap_recovery (d : ℕ) (dp : 0<d) {a b v : ℝ} (ap : 0<a) (bp : 0<b) (vu : 1≤v) :
    ∃ H G : ℕ, 0<G ∧ G<H ∧ H.Coprime G ∧
      b*v≤((d*G:ℕ):ℝ) ∧ ((d*G:ℕ):ℝ)≤b*v+d ∧
      a*v^2≤((d*H:ℕ):ℝ) ∧ ((d*H:ℕ):ℝ)≤a*v^2+(b+d*a/b+2*d)*v := by
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have vp : 0<v := by linarith
  let x := b*v/d
  let y := a*v/b
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  let G := ⌈x⌉₊
  let w := ⌈y⌉₊
  have gx : x≤(G:ℝ) := Nat.le_ceil _
  have wy : y≤(w:ℝ) := Nat.le_ceil _
  have gx' : (G:ℝ)≤x+1 := (Nat.ceil_lt_add_one xp.le).le
  have wy' : (w:ℝ)≤y+1 := (Nat.ceil_lt_add_one yp.le).le
  have gp : 0<G := by exact_mod_cast xp.trans_le gx
  have wp : 0<w := by exact_mod_cast yp.trans_le wy
  have hg : G<G*w+1 := by have e := Nat.le_mul_of_pos_right G wp; omega
  refine ⟨G*w+1,G,gp,hg,?_,?_,?_,?_,?_⟩
  · change Nat.gcd (G*w+1) G=1
    simp [Nat.mul_comm G w,Nat.gcd_comm]
  all_goals push_cast
  · exact (show (d:ℝ)*x=b*v by dsimp [x];field_simp) ▸ mul_le_mul_of_nonneg_left gx dr.le
  · have e := mul_le_mul_of_nonneg_left gx' dr.le
    have e' : (d:ℝ)*(x+1)=b*v+d := by dsimp [x]; field_simp
    exact e.trans_eq e'
  · have e := mul_le_mul_of_nonneg_left (mul_le_mul gx wy yp.le (Nat.cast_nonneg G)) dr.le
    have eq : (d:ℝ)*(x*y)=a*v^2 := by dsimp [x,y]; field_simp
    rw [eq] at e
    linarith only [e,dr]
  · have e := mul_le_mul_of_nonneg_left (mul_le_mul gx' wy' (Nat.cast_nonneg w) (by positivity)) dr.le
    have eq : (d:ℝ)*((x+1)*(y+1))=a*v^2+(b+d*a/b)*v+d := by
      dsimp [x,y]; field_simp; ring
    rw [eq] at e
    nlinarith only [e,mul_nonneg dr.le (sub_nonneg.mpr vu)]

end Shellsort.F09.Rate
end
