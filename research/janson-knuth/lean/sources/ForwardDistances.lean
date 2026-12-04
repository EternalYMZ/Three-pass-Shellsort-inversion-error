import IdealAllPivots
import WidthTransport

noncomputable section
namespace Shellsort.JK
open Real Finset MeasureTheory Spacing
open scoped BigOperators

/-- Forward distance represented in (0,1], so coincident physical sources
have forward distance one as required by the left-open pivot arc. -/
def positiveFraction (v : ℝ) : ℝ := 1-Int.fract (-v)

theorem positiveFraction_range (x : ℝ) : positiveFraction x∈Set.Ioc 0 1 := by
  dsimp [positiveFraction]
  exact ⟨by linarith only [Int.fract_lt_one (-x)],by linarith only [Int.fract_nonneg (-x)]⟩

theorem positiveFraction_lift (x : ℝ) : ∃ k : ℤ, x=positiveFraction x+k := by
  refine ⟨-⌊-x⌋-1,?_⟩
  change x=1-(-x-(⌊-x⌋:ℝ))+((-⌊-x⌋-1:ℤ):ℝ)
  push_cast; ring

theorem positiveFraction_unique {x z : ℝ} (bounds : z∈Set.Ioc 0 1) (lift : ∃ k : ℤ,x=z+k) :
    positiveFraction x=z := by
  obtain ⟨k,e⟩ := lift
  have f : Int.fract (-x)=Int.fract (1-z) := Int.fract_eq_fract.mpr ⟨-k-1,by push_cast; linarith only [e]⟩
  have g : Int.fract (1-z)=1-z := Int.fract_eq_self.mpr ⟨by linarith only [bounds.2],by linarith only [bounds.1]⟩
  rw [g] at f
  dsimp [positiveFraction]
  linarith only [f]

theorem positiveFraction_perturb {x δ e : ℝ} (size : |δ|≤e) :
    |positiveFraction (x+δ)-positiveFraction x| ≤ e+
      (if positiveFraction x≤e ∨ 1-e≤positiveFraction x then 1 else 0) := by
  have ep := (abs_nonneg δ).trans size
  have base := positiveFraction_range x
  have new := positiveFraction_range (x+δ)
  split
  · rw [abs_le]; constructor <;> linarith only [ep,base.1,base.2,new.1,new.2]
  · rename_i middle
    have neg := abs_le.mp size
    push Not at middle
    have good : positiveFraction x+δ∈Set.Ioc 0 1 := ⟨by linarith only [middle.1,neg.1],by linarith only [middle.2,neg.2]⟩
    obtain ⟨k,rep⟩ := positiveFraction_lift x
    rw [positiveFraction_unique (x:=x+δ) good ⟨k,by linarith only [rep]⟩]
    simpa only [add_sub_cancel_left,add_zero] using size

private theorem threshold_rep {o s p : ℝ} (ho : o∈Set.Ico 0 1) (hs : s∈Set.Ico 0 1) (hp : p∈Set.Ico 0 1) :
    (if o<s ∧ s≤o+p then (1:ℕ) else 0)+(if o<s+1 ∧ s+1≤o+p then 1 else 0) =
    (if positiveFraction (s-o)≤p then 1 else 0) := by
  by_cases lt : o<s
  · have e : positiveFraction (s-o)=s-o := positiveFraction_unique ⟨by linarith,by linarith only [ho.1,hs.2]⟩ ⟨0,by simp⟩
    rw [e]
    have n : ¬s+1≤o+p := by linarith only [lt,hp.2]
    simp [lt,n,add_comm]
  · have e : positiveFraction (s-o)=s-o+1 := positiveFraction_unique
      ⟨by linarith only [hs.1,ho.2],by linarith only [le_of_not_gt lt]⟩ ⟨-1,by norm_num⟩
    rw [e]
    have b : o<s+1 := by linarith only [ho.2,hs.1]
    simp only [lt,false_and,ite_false,b,true_and,zero_add]
    apply if_congr _ rfl rfl
    constructor <;> intro a <;> linarith only [a]

/-- The true continuous pivot width score is the common integrated cost of
its labelled forward distances. The formula permits ties. -/
theorem labelled_pivot_width {m : ℕ} (a : Fin (m+1)→ℝ) (ha : ∀ i,a i∈Set.Ico 0 1)
    (o : Fin (m+1)) :
    (∫ p in Set.Ico (0:ℝ) 1, |(labelledArcCount a (a o) p:ℝ)-(⌊((m+1:ℕ):ℝ)*p⌋:ℝ)|) =
      widthLoss (h:=m+1) (fun s => positiveFraction (a (o.succAbove s)-a o)) := by
  apply setIntegral_congr_fun measurableSet_Ico
  intro p hp
  dsimp only
  congr 2
  unfold labelledArcCount
  simp only [threshold_rep (ha o) (ha _) hp]
  rw [Fin.sum_univ_succAbove _ o,sub_self]
  have zero : positiveFraction 0=1 := positiveFraction_unique ⟨by norm_num,by norm_num⟩ ⟨-1,by norm_num⟩
  simp only [zero,not_le_of_gt hp.2,ite_false,zero_add,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,step]
  rfl

end Shellsort.JK
