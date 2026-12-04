import RegularArcTrials
import JKSign.Physical

noncomputable section
namespace Shellsort.JK
open MeasureTheory Finset
open scoped BigOperators

private theorem convex_shortfall (k l : ℕ) :
    0 ≤ ((k-l:ℕ):ℝ)-2*((k-(l+1):ℕ):ℝ)+((k-(l+2):ℕ):ℝ) := by
  have d : 2*(k-(l+1)) ≤ (k-l)+(k-(l+2)) := by omega
  have dr : 2*((k-(l+1):ℕ):ℝ) ≤ ((k-l:ℕ):ℝ)+((k-(l+2):ℕ):ℝ) := by exact_mod_cast d
  linarith

set_option maxHeartbeats 500000 in
/-- Count shortfall for arbitrary finite independent, identically distributed
displacements of a regular polygon, applied directly to labelled coordinates. -/
theorem regular_shortfall {h : ℕ} (hh : 0<h) {α : Type*} [Fintype α] (w : α→ℝ)
    (pos : ∀ a,0≤w a) (norm : ∑ a,w a=1) (d : α→ℝ) (k : ℕ) (hk : k≤h)
    (x : ℝ) (hx : x∈Set.Ico 0 1) :
    mean (productWeight (fun _ : Fin h => w)) (fun z =>
      ((k-labelledArcCount (fun i => regularPoint i (d (z i))) x ((k:ℝ)/h):ℕ):ℝ)) ≤
      mean (bernoulliVectorWeight ((k:ℝ)/h) h) (fun z => ((k-bitCount z:ℕ):ℝ)) := by
  let _ : NeZero h := ⟨hh.ne'⟩
  let E := fun (i : Fin h) (v : α) => decide ((i.val:ZMod h)∈CircleGrid.nextResidues h k ⌊(h:ℝ)*(x-d v)⌋)
  let p := fun i => eventMarginal w (E i)
  have prob (i : Fin h) : p i∈Set.Icc 0 1 := by
    constructor
    · exact sum_nonneg (fun v _ => by split <;> simp [pos])
    · calc p i ≤ ∑ v,w v := sum_le_sum (fun v _ => by split <;> simp [pos])
           _ = _ := norm
  have raw (i : Fin h) : p i=mean w (fun v => CircleGrid.hit k x (i.val:ZMod h) (d v)) := by
    simp [p,E,eventMarginal,CircleGrid.hit,mean,mul_ite]
  have equiv (i : Fin h) : (i.val:ZMod h)=ZMod.finEquiv h i := by
    cases h with
    | zero => exact i.elim0
    | succ n => exact ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) i)
  have sum (v : α) : ∑ i : Fin h, CircleGrid.hit k x (i.val:ZMod h) (d v)=(k:ℝ) := by
    simp only [equiv]
    exact ((ZMod.finEquiv h).toEquiv.sum_comp (fun s => CircleGrid.hit k x s (d v))).trans (CircleGrid.sum_hit hk x (d v))
  have sumP : ∑ i,p i=(h:ℝ)*((k:ℝ)/h) := by
    simp only [raw,←prefix_mean_finset_sum,sum,mean_const w norm]
    field_simp
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have realCount (z : Fin h→α) := physical_grid_count (fun i => d (z i)) x hx k hk
  let W := productWeight (fun _ : Fin h => w)
  let f := fun l : ℕ => ((k-l:ℕ):ℝ)
  let r := fun z : Fin h→α => labelledArcCount (fun i => regularPoint i (d (z i))) x ((k:ℝ)/h)
  have point (z : Fin h→α) : r z=bitCount (fun i => E i (z i)) := realCount z
  have replace : mean W (fun z => f (r z)) = mean W (fun z => f (bitCount (fun i => E i (z i)))) :=
    congrArg (mean W) (funext (fun z => congrArg f (point z)))
  have projection := productWeight_event_projection (β:=fun _ : Fin h => α) (fun _ => w) E (fun _ => norm)
    (fun z => f (bitCount z))
  have convex := bernoulli_convex_order (f:=f) p ((k:ℝ)/h) prob
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hk)⟩ sumP (convex_shortfall k)
  exact (replace.trans projection).le.trans convex

/-- Regular-grid shifts by integer multiples of 1/g never collide when h,g
are coprime, even though their displacement law can have atoms. -/
theorem regular_integer_points_injective {h g : ℕ} (hh : 0<h) (hg : 0<g)
    (hc : h.Coprime g) (b : Fin h→ℕ) :
    Function.Injective (fun i => regularPoint i ((b i:ℝ)/g)) := by
  intro i j eq
  obtain ⟨q,e⟩ := Int.fract_eq_fract.mp eq
  change (b i:ℝ)/g+(i:ℝ)/h-((b j:ℝ)/g+(j:ℝ)/h)=(q:ℝ) at e
  have gh : (g:ℝ)≠0 := by positivity
  have hp : (h:ℝ)≠0 := by positivity
  field_simp at e
  have z : (b i:ℤ)*h+(i.val:ℤ)*g-((b j:ℤ)*h+(j.val:ℤ)*g)=q*g*h := by
    exact_mod_cast (show (b i:ℝ)*h+(i:ℝ)*g-((b j:ℝ)*h+(j:ℝ)*g)=(q:ℝ)*g*h by linarith only [e])
  have modEq := congrArg (fun a : ℤ => (a:ZMod h)) z
  push_cast at modEq
  simp only [ZMod.natCast_self,mul_zero,zero_add,sub_eq_zero] at modEq
  have cg : IsUnit (g:ZMod h) := (ZMod.isUnit_iff_coprime g h).mpr hc.symm
  have same : (i.val:ZMod h)=(j.val:ZMod h) := cg.mul_left_inj.mp modEq
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val same

end Shellsort.JK
