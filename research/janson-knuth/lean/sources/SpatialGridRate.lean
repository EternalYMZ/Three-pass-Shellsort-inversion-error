import Shellsort.F09CertificateHeat
import Mathlib.Analysis.Convex.Quasiconvex

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real Set MeasureTheory
open scoped BigOperators

def gridMean (g : ℕ) (f : ℝ → ℝ) := (∑ i ∈ range g, f ((i:ℝ)/g))/(g:ℝ)

/-- The integral of an increasing profile lies between its two rectangle sums. -/
theorem increasing_grid {g : ℕ} (hg : 0<g) {f : ℝ → ℝ} (fc : Continuous f)
    (fm : MonotoneOn f (Set.Icc 0 1)) :
    (∫ x : ℝ in 0..1, f x)-gridMean g f ∈ Set.Icc 0 ((f 1-f 0)/g) := by
  let u := fun i : ℕ => (i:ℝ)/g
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have start : u 0=0 := by simp [u]
  have last : u g=1 := div_self gp.ne'
  have wid (i : ℕ) : u (i+1)-u i = 1/(g:ℝ) := by dsimp [u]; push_cast; ring
  have mon : Monotone u := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) gp.le
  have cells (i : ℕ) (hi : i<g) :
      (f (u i)/g ≤ ∫ x in u i..u (i+1), f x) ∧
      (∫ x in u i..u (i+1),f x) ≤ f (u (i+1))/g := by
    have le := mon (Nat.le_succ i)
    have a : 0≤u i := by dsimp [u]; positivity
    have b : u (i+1)≤1 := last ▸ mon hi
    have l := intervalIntegral.integral_mono_on (μ:=volume) le
      (intervalIntegrable_const (c:=f (u i))) (fc.intervalIntegrable _ _)
      (fun x hx => fm ⟨a,le.trans b⟩ ⟨a.trans hx.1,hx.2.trans b⟩ hx.1)
    have r := intervalIntegral.integral_mono_on (μ:=volume) le
      (fc.intervalIntegrable _ _) (intervalIntegrable_const (c:=f (u (i+1))))
      (fun x hx => fm ⟨a.trans hx.1,hx.2.trans b⟩ ⟨a.trans le,b⟩ hx.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,wid] at l r
    constructor
    · simpa only [div_eq_mul_inv,one_mul,mul_comm (g:ℝ)⁻¹] using l
    · simpa only [div_eq_mul_inv,one_mul,mul_comm (g:ℝ)⁻¹] using r
  have lo := sum_le_sum (s:=range g) (fun i hi => (cells i (mem_range.mp hi)).1)
  have hi := sum_le_sum (s:=range g) (fun i hi => (cells i (mem_range.mp hi)).2)
  have cover := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (n:=g) (a:=u)
    (fun _ _ => fc.intervalIntegrable _ _)
  rw [start,last] at cover
  rw [cover,←sum_div] at lo hi
  have shift : (∑ i ∈ range g, f (u (i+1))) + f 0 =
      (∑ i ∈ range g, f (u i))+f 1 := by
    simpa only [start,last] using
      ((sum_range_succ' (fun i => f (u i)) g).symm.trans (sum_range_succ (fun i => f (u i)) g))
  change 0≤_ - (∑ i ∈ range g, f (u i))/g ∧ _ ≤ _
  constructor
  · exact sub_nonneg.mpr lo
  · unfold gridMean
    change _ - (∑ i ∈ range g,f (u i))/g ≤ _
    rw [sub_le_iff_le_add]
    apply hi.trans_eq
    rw [←add_div]; congr 1; linarith

private theorem profile_half_increasing (lam t : ℝ) :
    MonotoneOn (fun x => profile lam (t,x)) (Set.Icc 0 (1/2:ℝ)) := by
  let δ := max 0 (lam*v t)
  have d0 : 0≤δ := le_max_left ..
  intro x hx y hy hxy
  apply sqrt_le_sqrt
  have xx : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have rr : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have S := ((V_spatial_concave d0).quasiconcaveOn (V δ x)).ordConnected
  exact (S.out (show x∈{z∈Set.Icc (0:ℝ) 1 | V δ x≤V δ z} from ⟨xx,le_rfl⟩)
    (show 1-x∈{z∈Set.Icc (0:ℝ) 1 | V δ x≤V δ z} from ⟨rr,(V_symm d0 xx).symm.le⟩)
    ⟨hxy,by linarith [hy.2,hx.2]⟩).2

/-- Uniform O(1/g) spatial Riemann error at all thresholds and heat clocks. -/
theorem profile_grid_error (g : ℕ) (hg : 0<g) (lam t : ℝ) :
    |gridMean g (fun x => profile lam (t,x)) - (∫ x : ℝ in 0..1, profile lam (t,x))| ≤ 1/g := by
  let F := fun x => profile lam (t,x)
  let P := fun x : ℝ => F (min x (1/2))
  let Q := fun x : ℝ => -P (1-x)
  let M := F (1/2)
  have fc : Continuous F := (profile_cont lam).comp (continuous_const.prodMk continuous_id)
  have pc : Continuous P := fc.comp (continuous_id.min continuous_const)
  have qc : Continuous Q := (pc.comp (continuous_const.sub continuous_id)).neg
  have pm : MonotoneOn P (Set.Icc 0 1) := by
    intro x hx y hy xy
    exact profile_half_increasing lam t ⟨le_min hx.1 (by norm_num),min_le_right ..⟩
      ⟨le_min hy.1 (by norm_num),min_le_right ..⟩ (min_le_min_right _ xy)
  have qm : MonotoneOn Q (Set.Icc 0 1) := by
    intro x hx y hy xy
    exact neg_le_neg (pm ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith))
  have both (x : ℝ) (hx : x∈Set.Icc 0 1) : F x = P x-Q x-M := by
    have symm : F (1-x)=F x := by dsimp [F,profile]; rw [V_symm (le_max_left ..) hx]
    dsimp [P,Q,M]
    by_cases h : x≤1/2
    · rw [min_eq_left h,min_eq_right (by linarith : 1/2≤1-x)]; ring
    · rw [min_eq_right (by linarith : 1/2≤x),min_eq_left (by linarith : 1-x≤1/2),symm];ring
  have span : P 1-P 0 ≤ 1 := by
    have t0 : 0≤P 0 := sqrt_nonneg _
    have bound : P 1≤1 := by
      dsimp [P,F,profile]
      norm_num only [show min (1:ℝ) (1/2)=1/2 by norm_num]
      apply sqrt_le_one.mpr
      change (1/2:ℝ)*(1-1/2) - 2/π^2*(∑' i, mode i _ (1/2)) ≤ 1
      have p : 0≤2/π^2*(∑' i,mode i (max 0 (lam*v t)) (1/2)) :=
        mul_nonneg (by positivity) (tsum_nonneg (fun i => mode_nonneg ..))
      linarith
    linarith
  have spanQ : Q 1-Q 0=P 1-P 0 := by simp [Q]; ring
  have w (i : ℕ) (hi : i∈range g) : (i:ℝ)/g∈Set.Icc 0 1 :=
    ⟨by positivity,(div_le_one (by exact_mod_cast hg : (0:ℝ)<g)).mpr (by exact_mod_cast (mem_range.mp hi).le)⟩
  have grids : gridMean g F=gridMean g P-gridMean g Q-M := by
    unfold gridMean
    rw [sum_congr rfl (fun i hi => both _ (w i hi)),sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have integrals : (∫ x : ℝ in 0..1, F x) = (∫ x : ℝ in 0..1, P x)-(∫ x : ℝ in 0..1,Q x)-M := by
    rw [intervalIntegral.integral_congr (fun x hx => both x (by simpa using hx)),
      intervalIntegral.integral_sub (f:=fun x => P x-Q x) (g:=fun _ => M) ((pc.sub qc).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (pc.intervalIntegrable _ _) (qc.intervalIntegrable _ _),
      intervalIntegral.integral_const]; simp
  have p := increasing_grid hg pc pm
  have q := increasing_grid hg qc qm
  rw [spanQ] at q
  have cap := div_le_div_of_nonneg_right span (Nat.cast_nonneg g (α:=ℝ))
  change |gridMean g F-(∫ x : ℝ in 0..1,F x)|≤_
  rw [grids,integrals,abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2,cap]

end Shellsort.F09.Rate
end