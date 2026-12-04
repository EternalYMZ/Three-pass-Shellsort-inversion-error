import PhysicalGridChart
import GridPairTransfer

noncomputable section
namespace Shellsort.JK
open Finset Real IntegerWidth
open scoped BigOperators

theorem positiveFraction_int_add (x : ℝ) (k : ℤ) : positiveFraction (x+k)=positiveFraction x := by
  obtain ⟨l,e⟩ := positiveFraction_lift x
  exact positiveFraction_unique (positiveFraction_range x) ⟨l+k,by push_cast; linarith only [e]⟩

theorem normalized_distance {g : ℕ} (hg : 0<g) (o s : Fin g) :
    (distance o s:ℝ)/g = positiveFraction ((s.val:ℝ)/g-(o.val:ℝ)/g) := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have b := mem_Icc.mp (distance_bounds o s)
  symm
  apply positiveFraction_unique ⟨div_pos (by exact_mod_cast (show 0<distance o s by omega)) gp,
    (div_le_one gp).mpr (by exact_mod_cast b.2)⟩
  unfold distance
  split
  · rename_i lt; refine ⟨0,?_⟩; rw [Nat.cast_sub lt.le]; push_cast; ring
  · refine ⟨-1,?_⟩; rw [Nat.cast_sub (show o.val≤s.val+g by have := o.isLt; omega),Nat.cast_add]
    push_cast; field_simp; ring

theorem positiveFraction_fract_sub (a b : ℝ) :
    positiveFraction (Int.fract a-Int.fract b)=positiveFraction (a-b) := by
  have e : Int.fract a-Int.fract b=(a-b)+((⌊b⌋-⌊a⌋:ℤ):ℝ) := by unfold Int.fract; push_cast; ring
  rw [e,positiveFraction_int_add]

theorem normalized_slot (g v : ℕ) (hg : 0<g) :
    ((v%g:ℕ):ℝ)/g = Int.fract ((v:ℝ)/g) := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  symm
  let q := v/g
  apply Int.fract_eq_iff.mpr
  refine ⟨by positivity,(div_lt_one gp).mpr (by exact_mod_cast Nat.mod_lt v hg),⟨(q:ℤ),?_⟩⟩
  have e := Nat.mod_add_div v g
  have eq : ((v%g:ℕ):ℝ)+(g:ℝ)*(v/g:ℕ)=(v:ℝ) := by exact_mod_cast e
  change (v:ℝ)/g-((v%g:ℕ):ℝ)/g=(q:ℝ)
  rw [←sub_div,div_eq_iff gp.ne']
  change ((v%g:ℕ):ℝ)+(g:ℝ)*(q:ℝ)=v at eq
  linarith only [eq]

theorem separation_lift {h : ℕ} (hh : 0<h) (i j : Fin h) (ne : i≠j) :
    ∃ u : ℕ,0<u ∧ u<h ∧ ∃ k : ℤ,(i.val:ℝ)/h-(j.val:ℝ)/h=(u:ℝ)/h+k := by
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  by_cases lt : j.val < i.val
  · refine ⟨i.val-j.val,by omega,by have := i.isLt; omega,0,?_⟩
    rw [Nat.cast_sub lt.le]; push_cast; ring
  · have diff : i.val < j.val := by have : i.val≠j.val := fun e => ne (Fin.ext e); omega
    refine ⟨i.val+h-j.val,by have := j.isLt; omega,by omega,-1,?_⟩
    rw [Nat.cast_sub (by have := j.isLt; omega : j.val ≤ i.val+h),Nat.cast_add]
    push_cast; field_simp; ring

theorem labelled_pair_transfer {h g m : ℕ} (hh : 0<h) (large : 6*h≤g)
    (t : ℝ) (ht : t∈Set.Icc 0 1) (i j I J : Fin h) (ij : i≠j) (IJ : I≠J)
    (δ : (Fin h→Fin m→Bool)→ℝ) (bound : ∀ z,|δ z|≤3/(g:ℝ)) :
    let W := productWeight (fun _ : Fin h => bernoulliVectorWeight t m)
    let a := fun z : Fin h→Fin m→Bool => (I.val:ℝ)/h-(J.val:ℝ)/h+((bitCount (z i):ℝ)-bitCount (z j))/g
    mean W (fun z => |positiveFraction (a z+δ z)-positiveFraction (a z)|) ≤ (3+14*(h:ℝ))/g := by
  obtain ⟨u,hu,last,k,rep⟩ := separation_lift hh I J IJ
  dsimp only
  rw [rep]
  have eq (b c : ℝ) : positiveFraction ((u:ℝ)/h+k+b+c)=positiveFraction ((u:ℝ)/h+b+c) := by
    rw [show (u:ℝ)/h+k+b+c=((u:ℝ)/h+b+c)+k by ring,positiveFraction_int_add]
  have eq' (b : ℝ) : positiveFraction ((u:ℝ)/h+k+b)=positiveFraction ((u:ℝ)/h+b) := by
    rw [show (u:ℝ)/h+k+b=((u:ℝ)/h+b)+k by ring,positiveFraction_int_add]
  simp_rw [eq,eq']
  exact expected_forward_perturb hh hu last large t ht i j ij δ bound

end Shellsort.JK
