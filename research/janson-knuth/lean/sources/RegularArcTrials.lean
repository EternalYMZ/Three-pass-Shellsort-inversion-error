import CircleArcLabels
import Shellsort.F09PhaseCenters

noncomputable section
namespace Shellsort.JK
open Finset MeasureTheory
open scoped BigOperators

/-- Label i starts at i/h and receives its own displacement, reduced onto one turn. -/
def regularPoint {h : ℕ} (i : Fin h) (d : ℝ) : ℝ := Int.fract (d+(i:ℝ)/h)

private theorem arc_indicator {h : ℕ} [NeZero h] (i : Fin h) (d x : ℝ) (hx : x∈Set.Ico 0 1)
    (k : ℕ) (hk : k≤h) :
    let y := regularPoint i d
    (if x<y ∧ y≤x+(k:ℝ)/h then (1:ℕ) else 0) +
      (if x<y+1 ∧ y+1≤x+(k:ℝ)/h then 1 else 0) =
      (if (i.val:ZMod h)∈CircleGrid.nextResidues h k ⌊(h:ℝ)*(x-d)⌋ then 1 else 0) := by
  let w := d+(i:ℝ)/h
  let y := Int.fract w
  let v : ℝ := (k:ℝ)/h
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr (NeZero.pos h)
  have hl : v≤1 := (div_le_one hp).mpr (by exact_mod_cast hk)
  have lo := Int.fract_nonneg w
  have hi := Int.fract_lt_one w
  have lift : ∀ z : ℤ, ((z:ZMod h)=(i.val:ZMod h)) ↔ ∃ q : ℤ, z=(i.val:ℤ)+h*q := by
    intro z
    rw [eq_comm,←Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨q,hq⟩; exact ⟨q,by omega⟩
    · rintro ⟨q,rfl⟩; exact ⟨q,by ring⟩
  have loc (q : ℤ) : d+((i.val:ℤ)+(h:ℤ)*q:ℤ)/ (h:ℝ) = w+(q:ℝ) := by
    push_cast
    dsimp [w]
    field_simp; ring
  have physical : ((i.val:ZMod h)∈CircleGrid.nextResidues h k ⌊(h:ℝ)*(x-d)⌋) ↔
      (x<y ∧ y≤x+v) ∨ (x<y+1 ∧ y+1≤x+v) := by
    rw [CircleGrid.mem_shifted_grid_iff]
    constructor
    · rintro ⟨z,hz,b,c⟩
      obtain ⟨q,rfl⟩ := (lift z).mp hz
      rw [loc] at b c
      let l := ⌊w⌋+q
      have repr : w+(q:ℝ)=y+(l:ℝ) := by change w+(q:ℝ)=(w-(⌊w⌋:ℝ))+((⌊w⌋+q:ℤ):ℝ); rw [Int.cast_add]; ring
      rw [repr] at b c
      have low : 0≤l := by
        by_contra! bad
        have neg : (l:ℝ)≤-1 := by exact_mod_cast (show l≤ -1 by omega)
        dsimp [y] at b; linarith only [neg,b,hx.1,hi]
      have high : l≤1 := by
        by_contra! bad
        have two : (2:ℝ)≤l := by exact_mod_cast (show 2≤l by omega)
        change y+(l:ℝ)≤x+v at c
        dsimp [y] at c; linarith only [lo,c,hx.2,hl,two]
      rcases (show l=0 ∨ l=1 by omega) with e|e
      · exact Or.inl (by simpa only [e,Int.cast_zero,add_zero] using And.intro b c)
      · exact Or.inr (by simpa only [e,Int.cast_one] using And.intro b c)
    · intro hit
      have build (l : ℤ) (b : x<y+(l:ℝ)) (c : y+(l:ℝ)≤x+v) :
          ∃ z : ℤ, (z:ZMod h)=(i.val:ZMod h) ∧ x<d+(z:ℝ)/h ∧ d+(z:ℝ)/h≤x+(k:ℝ)/h := by
        let q := l-⌊w⌋
        refine ⟨i.val+(h:ℤ)*q,(lift _).mpr ⟨q,rfl⟩,?_⟩
        rw [loc]
        have repr : w+(q:ℝ)=y+(l:ℝ) := by change w+((l-⌊w⌋:ℤ):ℝ)=(w-(⌊w⌋:ℝ))+(l:ℝ); rw [Int.cast_sub]; ring
        rw [repr]; exact ⟨b,c⟩
      rcases hit with h|h
      · exact build 0 (by simpa only [Int.cast_zero,add_zero] using h.1) (by simpa only [Int.cast_zero,add_zero] using h.2)
      · exact build 1 (by simpa only [Int.cast_one] using h.1) (by simpa only [Int.cast_one] using h.2)
  change (if x<y ∧ y≤x+v then 1 else 0)+(if x<y+1 ∧ y+1≤x+v then 1 else 0) = _
  simp only [physical]
  split <;> split <;> simp_all; linarith

theorem physical_grid_count {h : ℕ} [NeZero h] (d : Fin h→ℝ) (x : ℝ) (hx : x∈Set.Ico 0 1)
    (k : ℕ) (hk : k≤h) :
    labelledArcCount (fun i => regularPoint i (d i)) x ((k:ℝ)/h) =
      bitCount (fun i => decide ((i.val:ZMod h)∈CircleGrid.nextResidues h k ⌊(h:ℝ)*(x-d i)⌋)) := by
  unfold labelledArcCount bitCount
  apply sum_congr rfl
  intro i _
  simpa using arc_indicator i (d i) x hx k hk

end Shellsort.JK
