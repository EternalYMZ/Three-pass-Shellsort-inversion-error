import ForwardDistances
import GridCollision

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

private theorem near_integer {a e : ℝ} (near : positiveFraction a≤e ∨ 1-e≤positiveFraction a) :
    ∃ k : ℤ, |a-k|≤e := by
  obtain ⟨k,eq⟩ := positiveFraction_lift a
  have bounds := positiveFraction_range a
  rcases near with l|r
  · exact ⟨k,by rw [show a-(k:ℝ)=positiveFraction a by linarith only [eq],abs_of_pos bounds.1]; exact l⟩
  · refine ⟨k+1,?_⟩
    rw [Int.cast_add,Int.cast_one,show a-(k+1)=positiveFraction a-1 by linarith only [eq],abs_of_nonpos (sub_nonpos.mpr bounds.2)]
    linarith only [r]

/-- Converting a forward-distance near the seam into the exact seven-slot
band used by the circular binomial-difference estimate. -/
theorem regular_seam_subset {h g u : ℕ} (hh : 0<h) (hu : 0<u) (last : u<h) (large : 6*h≤g)
    (z : ℤ) :
    let a := (u:ℝ)/h+(z:ℝ)/g
    (positiveFraction a≤3/(g:ℝ) ∨ 1-3/(g:ℝ)≤positiveFraction a) →
      (z:ZMod g).val∈nearSeparation h g (h-u) := by
  let _ : NeZero g := ⟨by omega⟩
  let r := (z:ZMod g).val
  have hg : 0<g := by omega
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have rg : r<g := ZMod.val_lt _
  have rep : (((r:ℤ):ZMod g))=(z:ZMod g) := by simp [r]
  obtain ⟨q,zq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r:ℤ) z g).mp rep
  have zq' : (z:ℝ)-r=(g:ℝ)*q := by exact_mod_cast zq
  dsimp only
  intro near
  obtain ⟨k,close⟩ := near_integer near
  let l := k-q
  have lr : (l:ℝ)=(k:ℝ)-q := Int.cast_sub ..
  have scaled : |(u:ℝ)*g+h*r-(l:ℝ)*h*g| ≤ 3*h := by
    have save := mul_le_mul_of_nonneg_right close (mul_pos hp gp).le
    have id : ((u:ℝ)/h+(z:ℝ)/g-k)*((h:ℝ)*g) = (u:ℝ)*g+h*r-(l:ℝ)*h*g := by
      rw [lr]; field_simp; nlinarith only [congrArg (fun w : ℝ => (h:ℝ)*w) zq']
    rw [←abs_of_pos (mul_pos hp gp),←abs_mul,abs_of_pos (mul_pos hp gp),id] at save
    exact save.trans_eq (by field_simp)
  have core : |(u:ℤ)*g+h*r-l*h*g| ≤ 3*h := by exact_mod_cast scaled
  have low : (g:ℤ)≤(u:ℤ)*g := by exact_mod_cast (show g≤u*g by simpa using Nat.mul_le_mul_right g hu)
  have high : ((u:ℤ)+1)*g≤(h:ℤ)*g := by exact_mod_cast Nat.mul_le_mul_right g last
  have rg' : 0≤(h:ℤ)*r := by positivity
  have rem : (h:ℤ)*r≤(h:ℤ)*g := by exact_mod_cast Nat.mul_le_mul_left h rg.le
  have wide : 3*(h:ℤ)<g := by exact_mod_cast (show 3*h<g by omega)
  obtain ⟨left,right⟩ := abs_le.mp core
  have one : l=1 := by
    by_contra! no
    rcases (show l≤0 ∨ 2≤l by omega) with small|big
    · have a := mul_nonpos_of_nonpos_of_nonneg small (show 0≤(h:ℤ)*g by positivity)
      nlinarith only [a,low,rg',wide,right]
    · have b := mul_le_mul_of_nonneg_right big (show 0≤(h:ℤ)*g by positivity)
      nlinarith only [b,high,rem,wide,left]
  rw [one,one_mul] at left right
  have sub : ((h-u:ℕ):ℤ)=h-u := Int.ofNat_sub last.le
  apply mem_filter.mpr
  refine ⟨mem_range.mpr rg,?_,?_⟩
  · exact_mod_cast (show ((h-u:ℕ):ℤ)*g≤h*r+3*h by rw [sub]; linarith only [left])
  · exact_mod_cast (show (h:ℤ)*r≤((h-u:ℕ):ℤ)*g+3*h by rw [sub]; linarith only [right])

end Shellsort.JK
