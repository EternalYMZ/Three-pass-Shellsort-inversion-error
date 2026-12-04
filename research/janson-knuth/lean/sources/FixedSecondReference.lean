import IdleFirstF09
import Shellsort.F09PhaseArcCostLimit

noncomputable section
namespace Shellsort.JK
open Filter Real Finset
open scoped Topology BigOperators

theorem fixed_arc_reference_limit (g j : ℕ) (hg : 0<g) (hj : j≤g) :
    Tendsto (fun h : ℕ => referenceArc h g j / sqrt h) atTop
      (𝓝 (sqrt (2/π)*sqrt (((j:ℝ)/g)*(1-(j:ℝ)/g)))) := by
  let p : ℝ := j/g
  let v := p*(1-p)
  let x := fun b : Bool => (if b then (1:ℝ) else 0)-p
  let H := fun m : ℕ => (m:ℝ)+1
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have p0 : 0≤p := div_nonneg (Nat.cast_nonneg _) gp.le
  have p1 : p≤1 := (div_le_one gp).mpr (by exact_mod_cast hj)
  have v0 : 0≤v := mul_nonneg p0 (sub_nonneg.mpr p1)
  have growth : Tendsto H atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have meanx : mean (bernoulliWeight p) x = 0 := by
    simp [mean,x,bernoulliWeight]; ring
  have varx : mean (bernoulliWeight p) (fun b => x b^2) = v := by
    simp [mean,x,v,bernoulliWeight]; ring
  have thirdx : mean (bernoulliWeight p) (fun b => |x b|^3) ≤ 1 := by
    apply (phaseMean_mono _ (bernoulliWeight_nonneg _ ⟨p0,p1⟩) (z:=fun _ => (1:ℝ)) _).trans_eq
      (mean_const _ (bernoulliWeight_sum _) _)
    intro b
    apply pow_le_one₀ (abs_nonneg _) _ 
    cases b <;> simp [x,abs_le] <;> constructor <;> linarith
  have hratio : Tendsto (fun m : ℕ => (m:ℝ)/H m) atTop (𝓝 1) := by
    have inv : Tendsto (fun m => (1:ℝ)/H m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop growth
    have aux := (tendsto_const_nhds (x:=(1:ℝ))).sub inv
    simp only [sub_zero] at aux
    apply aux.congr
    intro m
    dsimp [H]; field_simp; ring
  have lim := F09.independent_abs_limit_scaled
    (ι:=fun m : ℕ => Fin m) (α:=fun _ _ => Bool)
    (fun _ _ => bernoulliWeight p) (fun _ _ => x)
    (fun _ _ => bernoulliWeight_nonneg _ ⟨p0,p1⟩) (fun _ _ => bernoulliWeight_sum _)
    (fun _ _ => meanx) H (fun m => by dsimp [H]; positivity) growth 1 1 (by norm_num)
    (.of_forall (fun m => by simp [H]))
    (.of_forall (fun _ _ => ⟨varx.le.trans (by dsimp [v]; nlinarith [sq_nonneg p]),thirdx⟩))
    ⟨v,v0⟩ (by
      simp only [varx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change Tendsto _ atTop (𝓝 v)
      simpa only [one_mul,mul_div_right_comm] using hratio.mul_const v)
  let c := fun m : ℕ => (m:ℝ)*p - (((m+1)*j/g:ℕ):ℝ)
  have cb (m : ℕ) : |c m|≤1 := by
    have low : ((((m+1)*j/g:ℕ):ℝ))*g ≤ ((m:ℝ)+1)*j := by
      exact_mod_cast Nat.div_mul_le_self ((m+1)*j) g
    have high : ((m:ℝ)+1)*j < ((((m+1)*j/g:ℕ):ℝ)+1)*g := by
      rw [mul_comm _ (g:ℝ)]
      exact_mod_cast Nat.lt_mul_div_succ (a:=(m+1)*j) hg
    have pj : p*(g:ℝ) = j := div_mul_cancel₀ _ gp.ne'
    dsimp [c]
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_right (a:=(g:ℝ)) _ gp <;>
      nlinarith only [low,high,pj,mul_le_mul_of_nonneg_left p1 gp.le,
        Nat.cast_nonneg j (α:=ℝ),congrArg (fun a : ℝ => (m:ℝ)*a) pj,show (j:ℝ)≤g by exact_mod_cast hj]
  have shifted := phase_abs_shift_limit (fun m => bernoulliVectorWeight p m)
    (fun m (z : Fin m → Bool) => ∑ i, x (z i))
    (fun m => bernoulliVectorWeight_nonneg p ⟨p0,p1⟩ m)
    (fun m => bernoulliVectorWeight_sum _ m) H c growth 1 _ cb lim
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply shifted.congr
  intro m
  simp only [referenceArc,Nat.cast_add_one]
  congr 1
  apply congrArg (mean (bernoulliVectorWeight p m))
  funext z
  congr 1
  have cnt : (∑ i, (if z i then (1:ℝ) else 0)) = (bitCount z:ℝ) := by
    unfold bitCount
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> norm_num
  simp only [x,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,c,cnt]
  ring

def fixedReferenceCoefficient (g : ℕ) :=
  (∑ j ∈ (range g).erase 0, sqrt (2/π)*sqrt (((j:ℝ)/g)*(1-(j:ℝ)/g)))/2

theorem fixed_reference_limit (g : ℕ) (hg : 0<g) :
    Tendsto (fun h : ℕ => psi h g / sqrt h) atTop (𝓝 (fixedReferenceCoefficient g)) := by
  have lim := tendsto_finsetSum ((range g).erase 0) fun j hj =>
    fixed_arc_reference_limit g j hg (mem_range.mp (mem_erase.mp hj).2).le
  simpa only [psi,fixedReferenceCoefficient,← Finset.sum_div,div_right_comm] using lim.div_const 2

end Shellsort.JK
