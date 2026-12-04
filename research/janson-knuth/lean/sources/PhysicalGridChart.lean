import PhysicalLowSource
import PhysicalSlots

noncomputable section
namespace Shellsort.JK
open Finset IntegerWidth
open scoped BigOperators

def gridSource {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) : Fin h :=
  ⟨(-((i.val*g:ℕ):ZMod h)).val,ZMod.val_lt _⟩

theorem gridSource_cast {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) :
    ((gridSource g i).val:ZMod h) = -(i.val:ZMod h)*(g:ZMod h) := by
  simp [gridSource]

def gridSourceEquiv {h : ℕ} [NeZero h] (g : ℕ) (hc : h.Coprime g) : Equiv.Perm (Fin h) :=
  Equiv.ofBijective (gridSource g) ((Finite.injective_iff_bijective).mp (by
    intro i j eq
    have e := congrArg (fun s : Fin h => (s.val:ZMod h)) eq
    change ((gridSource g i).val:ZMod h)=((gridSource g j).val:ZMod h) at e
    rw [gridSource_cast,gridSource_cast] at e
    have unit := (ZMod.isUnit_iff_coprime g h).mpr hc.symm
    have same := neg_inj.mp (unit.mul_left_inj.mp e)
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val same))

def gridBase {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) : ℕ :=
  (i.val*g+(gridSource g i).val)/h

theorem gridBase_identity {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) :
    h*gridBase g i=i.val*g+(gridSource g i).val := by
  have d : h∣i.val*g+(gridSource g i).val := (ZMod.natCast_eq_zero_iff _ h).mp (by
    rw [Nat.cast_add,Nat.cast_mul,gridSource_cast]; ring)
  exact Nat.mul_div_cancel' d

theorem gridBase_error {h : ℕ} [NeZero h] (g : ℕ) (i : Fin h) :
    0≤(gridBase g i:ℝ)-(i:ℝ)*g/h ∧ (gridBase g i:ℝ)-(i:ℝ)*g/h<1 := by
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have e : (h:ℝ)*(gridBase g i:ℝ)=(i:ℝ)*g+(gridSource g i).val := by exact_mod_cast gridBase_identity g i
  constructor
  · apply sub_nonneg.mpr ((div_le_iff₀ hp).mpr ?_)
    linarith only [e,Nat.cast_nonneg (gridSource g i).val (α:=ℝ)]
  · rw [sub_lt_iff_lt_add,←sub_lt_iff_lt_add',lt_div_iff₀ hp]
    linarith only [e,show ((gridSource g i).val:ℝ)<h by exact_mod_cast (gridSource g i).isLt]

/-- The physical source labels are converted to origin slots in arc coordinates. -/
def physicalSlots {h g : ℕ} [NeZero h] [NeZero g] (hc : h.Coprime g) (z : Fin h→ℕ) (s : Fin h) : Fin g :=
  ⟨(gridBase g ((gridSourceEquiv g hc).symm s)+z s)%g,Nat.mod_lt _ (NeZero.pos g)⟩

theorem physicalSlots_phase {h g : ℕ} [NeZero h] [NeZero g] (hc : h.Coprime g) (z : Fin h→ℕ) (s : Fin h) :
    (h:ZMod g)*((physicalSlots hc z s).val:ZMod g)=(s.val:ZMod g)+(h:ZMod g)*z s := by
  let i := (gridSourceEquiv g hc).symm s
  have src : gridSource g i=s := (gridSourceEquiv g hc).apply_symm_apply s
  have e := congrArg (fun v : ℕ => (v:ZMod g)) (gridBase_identity g i)
  simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,mul_zero,zero_add,src] at e
  change (h:ZMod g)*(((gridBase g i+z s)%g:ℕ):ZMod g)=_
  rw [ZMod.natCast_mod,Nat.cast_add,mul_add,e]

private theorem distance_zmod {g : ℕ} (o s : Fin g) :
    (distance o s:ZMod g)=(s.val:ZMod g)-(o.val:ZMod g) := by
  unfold distance; split
  · rename_i lt; rw [Nat.cast_sub lt.le]
  · rw [Nat.cast_sub (show o.val≤s.val+g by have := o.isLt; omega),Nat.cast_add,ZMod.natCast_self,add_zero]

private theorem mask_distance {h g : ℕ} [NeZero g] (hc : h.Coprime g) (ell : ℕ) (hl : ell<g) (o s : Fin g) :
    Mode.physicalMask h ell ((h:ZMod g)*((s.val:ZMod g)-(o.val:ZMod g))) = decide (distance o s≤ell) := by
  unfold Mode.physicalMask
  have unit := (ZMod.isUnit_iff_coprime h g).mpr hc
  have bounds := mem_Icc.mp (distance_bounds o s)
  congr 1
  apply propext
  rw [←distance_zmod,mem_image]
  constructor
  · rintro ⟨k,hk,eq⟩
    push_cast at eq
    have eq' := unit.mul_right_inj.mp eq
    have ks := mem_range.mp hk
    have lift := congrArg ZMod.val eq'
    have kr : ((k:ZMod g)+1)=((k+1:ℕ):ZMod g) := by push_cast; rfl
    rw [kr,ZMod.val_natCast_of_lt (show k+1<g by omega)] at lift
    by_cases same : distance o s=g
    · rw [same,ZMod.natCast_self,ZMod.val_zero] at lift; omega
    · rw [ZMod.val_natCast_of_lt (by omega : distance o s<g)] at lift; omega
  · intro le
    refine ⟨distance o s-1,mem_range.mpr (by omega),?_⟩
    rw [show distance o s-1+1=distance o s by omega,Nat.cast_mul]

/-- The full physical count below any integer width coincides with the count
of positive clockwise distances in the genuine quotient-coordinate slots. -/
theorem physical_slots_count {N g : ℕ} [NeZero g] (hc : (N+1).Coprime g) (ell : ℕ) (hl : ell<g)
    (o : Fin (N+1)) (z : Fin (N+1)→ℕ) :
    Spectrum.arcCountFn (g:=g) ell o z=hits (physicalSlots hc z) o ell := by
  rw [hits_eq_count]
  unfold Spectrum.arcCountFn bitCount count
  rw [card_filter]
  dsimp only
  apply sum_congr rfl
  intro i _
  simp only [←physicalSlots_phase hc z (o.succAbove i),←physicalSlots_phase hc z o,←mul_sub,mask_distance hc ell hl,decide_eq_true_eq,distances]
  rfl

end Shellsort.JK
