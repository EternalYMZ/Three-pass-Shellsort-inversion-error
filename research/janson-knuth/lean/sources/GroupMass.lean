import GroupedOutcome

namespace Shellsort.JK.ThreePhase.Grouping

/-- Numbers of actual pivot slots in complete long and short triples. -/
def longSlots (n h : ℕ) := (n%h/3)*3*(n/h+1)
def shortSlots (n h : ℕ) := ((h-n%h)/3)*3*(n/h)
def leftoverSlots (n h : ℕ) := ((n%h)%3)*(n/h+1)+((h-n%h)%3)*(n/h)

theorem slots_partition (n h : ℕ) (hh : 0<h) :
    longSlots n h+shortSlots n h+leftoverSlots n h=n := by
  have rle := (Nat.mod_lt n hh).le
  have r := Nat.mod_add_div (n%h) 3
  have s := Nat.mod_add_div (h-n%h) 3
  have hr : n%h+(h-n%h)=h := Nat.add_sub_of_le rle
  have nsum := Nat.mod_add_div n h
  unfold longSlots shortSlots leftoverSlots
  nlinarith only [r,s,hr,nsum,congrArg (fun z => z*(n/h)) r,
    congrArg (fun z => z*(n/h)) s,congrArg (fun z => z*(n/h)) hr]

/-- If precisely one row is left, either a complete triple supplies
an actual pivot slot, or the whole input has length one. -/
theorem positive_triple_or_one {n h : ℕ} (hn : 0<n) (hh : 2≤h)
    (hs : (residual n h).length=1) :
    0<longSlots n h ∨ 0<shortSlots n h ∨ n=1 := by
  by_contra! none
  rw [residual_length] at hs
  have rle := (Nat.mod_lt n (by omega : 0<h)).le
  have noLong : n%h/3=0 := by
    by_contra! e
    have pos : 0<longSlots n h := by unfold longSlots; positivity
    omega
  have small : n%h<3 := by omega
  by_cases hm : n/h=0
  · have kn := Nat.mod_add_div n h
    simp only [hm,mul_zero,add_zero] at kn
    omega
  · have noShort : (h-n%h)/3=0 := by
      by_contra! e
      have mpos : 0<n/h := Nat.pos_of_ne_zero hm
      have pos : 0<shortSlots n h := by unfold shortSlots; positivity
      omega
    omega

/-- A strictly smaller cost in any group with positive pivot mass makes
the sum strict, allowing all other groups to tie their references. -/
theorem strict_group_sum {a b c A B C : ℝ} (ha : a≤A) (hb : b≤B) (hc : c≤C)
    (hs : a<A ∨ b<B ∨ c<C) : a+b+c < A+B+C := by
  rcases hs with h|h|h <;> linarith

end Shellsort.JK.ThreePhase.Grouping
