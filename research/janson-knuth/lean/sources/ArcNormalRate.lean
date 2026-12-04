import FieldAssembly

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

/-- The one quantitative normal-moment input for independent indicator
coordinates. Centering and the physical variance are explicit. -/
def IndicatorNormalBound (B : ℝ) : Prop :=
  ∀ (H : ℕ) (L : Fin H → ℕ) (t : ℝ), t∈Set.Icc 0 1 →
    ∀ e : ∀ s, (Fin (L s) → Bool) → Bool,
    let w := fun s => bernoulliVectorWeight t (L s)
    let z := fun s (x : Fin (L s) → Bool) => if e s x then (1:ℝ) else 0
    let p := fun s => eventMarginal (w s) (e s)
    |mean (productWeight w) (fun x => |∑ s, (z s (x s)-p s)|) -
      sqrt (2/π)*sqrt (∑ s,p s*(1-p s))| ≤ B

theorem indicator_mean {α : Type*} [Fintype α] (w : α → ℝ) (e : α → Bool) :
    mean w (fun x => if e x then (1:ℝ) else 0) = eventMarginal w e := by
  simp only [mean,eventMarginal,mul_ite,mul_one,mul_zero]

private theorem physical_variance_nonnegative {H G m r ell : ℕ} (o : Fin H) (y : ℕ) {t : ℝ}
    (ht : t∈Set.Icc 0 1) : 0≤sourceArcVariance H G m r ell o t y := by
  unfold sourceArcVariance
  apply sum_nonneg; intro s _
  have n0 := sourceCoordinateWeight_nonneg H m r t ht s
  have n1 := sourceCoordinateWeight_sum H m r t s
  apply mul_nonneg (sum_nonneg (fun x _ => by split <;> simp [n0]))
  apply sub_nonneg.mpr
  apply le_trans _ n1.le
  apply sum_le_sum; intro x _; split <;> simp [n0]

theorem arc_physical_normal_error {H G m r ell : ℕ} (gp : 0<G) (hc : H.Coprime G)
    (hr : r≤H) (he : ell<G) (o : Fin H) (y : ℕ) {t : ℝ} (ht : t∈Set.Icc 0 1)
    {B : ℝ} (normal : IndicatorNormalBound B) :
    |sameArcMean H G m r ell o y t-sqrt (2/π)*sqrt (sourceArcVariance H G m r ell o t y/H)|≤
      (4+B)/sqrt H := by
  let L (s : Fin H) := sourceTrialLength m r s.val
  let w (s : Fin H) := bernoulliVectorWeight t (L s)
  let e (s : Fin H) (x : Fin (L s) → Bool) := pivotArcHit H G o.val ell y s.val (bitCount x)
  let z (s : Fin H) (x : Fin (L s) → Bool) := if e s x then (1:ℝ) else 0
  let p (s : Fin H) := eventMarginal (w s) (e s)
  let f := fun (x : ∀ s, Fin (L s) → Bool) => ∑ s, (z s (x s)-p s)
  let k := (((H*ell/G):ℕ):ℝ)
  let c := (∑ s,p s)-k
  have ne := normal H L t ht e
  change |mean (productWeight w) (fun x => |f x|)-sqrt (2/π)*sqrt (sourceArcVariance H G m r ell o t y)|≤B at ne
  have drift := phaseArc_mean_drift H G m r ell o y t ht hr gp hc he
  have means (s : Fin H) : mean (w s) (z s)=p s := indicator_mean _ _
  change |(∑ s,mean (w s) (z s))-k|≤4 at drift
  simp_rw [means] at drift
  have shift := (phase_mean_abs_shift (productWeight w) f
    (productWeight_nonneg w (fun _ => bernoulliVectorWeight_nonneg t ht _))
    (productWeight_sum w (fun _ => bernoulliVectorWeight_sum t _)) c).trans drift
  have total := (abs_sub_le _ (mean (productWeight w) (fun x => |f x|)) _).trans (add_le_add shift ne)
  have eq (x : ∀ s,Fin (L s) → Bool) : f x+c=(∑ s,z s (x s))-k := by dsimp [f,c]; rw [sum_sub_distrib]; ring
  simp_rw [eq] at total
  unfold sameArcMean
  rw [sqrt_div (physical_variance_nonnegative o y ht),
    ←mul_div_assoc,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right total (sqrt_nonneg _)

/-- Finite, uniform error in each arc's standard deviation. The reciprocal
spatial weight vanishes at width zero, where both standard deviations are zero. -/
def widthWeight (G ell : ℕ) := 1/sqrt (ArcAveraging.width G ell)
def heatFloor (l : ℝ) := (1-exp (-4*π^2*l))/2

theorem width_average (G : ℕ) (gp : 0<G) :
    (∑ ell ∈ range G, widthWeight G ell)/(G:ℝ) ≤ 4 := by
  have eq : G-1+1=G := by omega
  have zero : widthWeight G 0=0 := by simp [widthWeight,ArcAveraging.width]
  rw [←eq,sum_range_succ',eq,zero,add_zero]
  exact ArcAveraging.average_width_inv_sqrt G gp

theorem arc_root_at_width {H G m r ell : ℕ} (gp : 0<G) (hc : H.Coprime G)
    (hr : r≤H) (he : ell<G) (o : Fin H) (y : ℕ) {t : ℝ} (ht : t∈Set.Ioo 0 1)
    {l : ℝ} (lp : 0<l) (lo : l≤(m:ℝ)/G^2) :
    |sqrt (sourceArcVariance H G m r ell o t y/H)-sqrt (V ((m:ℝ)/G^2*v t) ((ell:ℝ)/G))| ≤
      (arcError G H / (sqrt (heatFloor l)*sqrt (v t)))*widthWeight G ell := by
  have ht' : t∈Set.Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
  have err := physical_arc_error (m:=m) o y gp hc he.le hr ht'
  have e0 : 0≤arcError G H := by dsimp [arcError]; positivity
  have vp : 0<v t := mul_pos ht.1 (sub_pos.mpr ht.2)
  have cp : 0<heatFloor l := by
    apply div_pos _ (by norm_num); apply sub_pos.mpr; apply exp_lt_one_iff.mpr
    nlinarith only [mul_pos (sq_pos_of_pos pi_pos) lp]
  by_cases z : ell=0
  · subst ell
    have zero (s : Fin H) (x : Fin (sourceTrialLength m r s.val) → Bool) :
        pivotArcHit H G o.val 0 y s.val (bitCount x)=false := by simp [pivotArcHit,pivotArcSites]
    have az : sourceArcVariance H G m r 0 o t y=0 := by
      change (∑ s : Fin H, eventMarginal _ (fun x => pivotArcHit H G o.val 0 y s.val (bitCount x)) * _) = 0
      apply sum_eq_zero; intro s _
      have ez : eventMarginal (sourceCoordinateWeight H m r t s)
          (fun x => pivotArcHit H G o.val 0 y s.val (bitCount x))=0 := by simp [eventMarginal,zero]
      rw [ez,zero_mul]
    simp [az,V,widthWeight,ArcAveraging.width]
  have xpos : 0<(ell:ℝ)/G := by
    have ep : (0:ℝ)<ell := by exact_mod_cast (Nat.pos_of_ne_zero z)
    positivity
  have xhi : (ell:ℝ)/G<1 := (div_lt_one (by exact_mod_cast gp : (0:ℝ)<G)).mpr (by exact_mod_cast he)
  have wp : 0<ArcAveraging.width G ell := lt_min xpos (sub_pos.mpr xhi)
  have floor := ArcAveraging.window_width_floor lp lo ⟨vp.le,(show v t≤1 by dsimp [v]; nlinarith [sq_nonneg (t-1/2)])⟩ ⟨xpos.le,xhi.le⟩
  rw [show (1-exp (-4*π^2*l))*v t/2=heatFloor l*v t by dsimp [heatFloor];ring] at floor
  have a0 := div_nonneg (physical_variance_nonnegative (G:=G) (m:=m) (r:=r) (ell:=ell) o y ht') (Nat.cast_nonneg H (α:=ℝ))
  have S : 0<heatFloor l*v t*ArcAveraging.width G ell := mul_pos (mul_pos cp vp) wp
  apply (ArcAveraging.sqrt_variance_error a0 (S.trans_le floor)).trans
  apply (div_le_div₀ e0 err (sqrt_pos.mpr S) (sqrt_le_sqrt floor)).trans_eq
  rw [sqrt_mul (mul_pos cp vp).le,sqrt_mul cp.le]
  dsimp [widthWeight]; ring

end Shellsort.F09.Rate
end