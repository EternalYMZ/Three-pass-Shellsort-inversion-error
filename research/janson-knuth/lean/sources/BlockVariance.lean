import ShallowMoments
import Shellsort.F09PhaseMixed
import Shellsort.F09PhaseVisits

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

private theorem arc_loss_le_distance (g ell x y : ℕ) (hg : 0<g) :
    (cyclicArcLoss g ell x y:ℝ) ≤ |(x:ℝ)-y| := by
  let d := (y+(g-x%g))%g
  have dx : d<g := Nat.mod_lt _ hg
  have inv : (x+(g-x%g))%g=0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt _ hg).le, Nat.mod_self]
  have first : cyclicArcLoss g ell x y ≤ min d (g-d) := min_le_right _ _
  rcases le_total x y with xy | yx
  · have ed : d=(y-x)%g := by
      dsimp [d]
      rw [show y+(g-x%g)=(y-x)+(x+(g-x%g)) by omega, Nat.add_mod,inv,Nat.add_zero,Nat.mod_mod]
    have z := first.trans (min_le_left _ _)
    rw [ed] at z
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast xy))]
    have z' := z.trans (Nat.mod_le _ _)
    rw [neg_sub]
    exact (show (cyclicArcLoss g ell x y:ℝ)≤((y-x:ℕ):ℝ) by exact_mod_cast z').trans_eq (Nat.cast_sub xy)
  · let a := (x-y)%g
    have ag : a<g := Nat.mod_lt _ hg
    have cancel : (d+a)%g=0 := by
      dsimp [d,a]
      rw [Nat.add_mod_mod, Nat.mod_add_mod,show y+(g-x%g)+(x-y)=x+(g-x%g) by omega,inv]
    have z : cyclicArcLoss g ell x y ≤ x-y := by
      by_cases zero : d=0
      · rw [zero] at first; omega
      · have lower : g≤d+a := by
          by_contra! no
          rw [Nat.mod_eq_of_lt no] at cancel
          omega
        rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt (by omega : d+a-g<g)] at cancel
        have one := first.trans (min_le_right _ _)
        have a' : a≤x-y := Nat.mod_le _ _
        omega
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast yx))]
    exact (show (cyclicArcLoss g ell x y:ℝ)≤((x-y:ℕ):ℝ) by exact_mod_cast z).trans_eq (Nat.cast_sub yx)

/-- The variance over a whole period of physical starting phases is
bounded by the root-mean-square distance of two independent binomial counts. -/
theorem full_trace_shallow (h g o ell y m : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1)
    (hg : 0<g) (hc : h.Coprime g) (hl : ell≤g) :
    fullArcTrace h g o ell y m t ≤ sqrt (2*(m:ℝ)*t) := by
  let A := Fin m → Bool
  let w := bernoulliVectorWeight t m
  let W := fun z : A×A => w z.1 * w z.2
  let f := fun z : A×A => (bitCount z.1:ℝ) - bitCount z.2
  have pos := bernoulliVectorWeight_nonneg t ht m
  have norm := bernoulliVectorWeight_sum t m
  have product (F : A×A→ℝ) : mean W F = mean w (fun x => mean w (fun y => F (x,y))) := by
    simp [mean,W,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
    rfl
  have total : ∑ z, W z = 1 := by
    have z := product (fun _ => 1)
    simp only [mean_const w norm] at z
    simpa [mean] using z
  have rad := Real.sq_sqrt (mul_nonneg (by positivity : 0≤2*(m:ℝ)) ht.1)
  have pair := phase_two_copy_square (bernoulliVectorWeight t m)
    (fun z : Fin m → Bool => (bitCount z:ℝ)) norm
  rw [phase_bitCount_exact_variance] at pair
  have moment : mean W (fun z => f z^2) = 2*((m:ℝ)*t*(1-t)) := (product _).trans pair
  have upper : mean W (fun z => |f z|) ≤ sqrt (2*(m:ℝ)*t) := by
    apply absMean_le_of_second W f (fun z => mul_nonneg (pos _) (pos _)) total _ (sqrt_nonneg _)
    rw [rad]
    change mean W (fun z => f z^2) ≤ _
    rw [moment]
    nlinarith only [mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) (sq_nonneg t)]
  rw [fullArcTrace_eq_phaseKernel _ _ _ _ _ _ _ hg hc hl]
  apply le_trans _ upper
  rw [product]
  apply phaseMean_mono w pos
  intro x
  exact phaseMean_mono w pos (fun z => arc_loss_le_distance g ell (bitCount x) (bitCount z) hg)

private theorem full_var_nonneg (h g o ell y m s : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    0≤fullArcVar h g o ell y m s t := by
  let w := bernoulliVectorWeight t m
  let f := fun (z : Fin m→Bool) => if (s+h*bitCount z)%g∈pivotArcSites h g o ell y then (1:ℝ) else 0
  have bounds := prefix_mean_bounds w f (bernoulliVectorWeight_nonneg t ht m) (bernoulliVectorWeight_sum t m)
    0 1 (fun z => by dsimp [f]; split <;> norm_num)
  exact mul_nonneg bounds.1 (sub_nonneg.mpr bounds.2)

private theorem partial_nonnegative_period (g h : ℕ) (hg : 0<g) (f : ℕ→ℝ)
    (nonneg : ∀ s,0≤f s) (period : ∀ s, f (s%g)=f s) :
    (∑ s ∈ range h, f s) ≤ ((h/g:ℕ)+1:ℝ)*(∑ s ∈ range g, f s) := by
  have full (q : ℕ) : (∑ s ∈ range (q*g),f s) = (q:ℝ)*∑ s ∈ range g,f s := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      have shift (s : ℕ) : f (q*g+s)=f s := by
        rw [←period (q*g+s),Nat.mul_comm q g,Nat.mul_add_mod_self_left,period]
      simp only [shift,Nat.cast_succ]; ring
  have hle : h≤(h/g+1)*g := (Nat.lt_mul_div_succ h hg).le.trans_eq (Nat.mul_comm _ _)
  have sums := sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.range_mono hle) (fun i _ _ => nonneg i)
  simpa only [full,Nat.cast_add_one] using sums

theorem physical_variance_blocks {n N : ℕ} (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (hg : 0<g) (desc : g≤N+1) (hc : (N+1).Coprime g) (hl : ell≤g) (y : ℕ) :
    let p := fun s : Fin N => physicalHitProbability g ell i t y s
    (∑ s, p s*(1-p s)) ≤ 4*((N+1:ℕ):ℝ)/g * sqrt (2*(((n/(N+1):ℕ):ℝ)+1)*t) := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let m := n/h
  let z := n%h
  let F := fun (k s : ℕ) => fullArcVar h g o.val ell y k s t
  let p := fun s : Fin N => physicalHitProbability g ell i t y s
  have pos (k s) := full_var_nonneg h g o.val ell y k s t ht
  have eq (s : Fin N) : p s*(1-p s)=F (sourceTrialLength m z (o.succAbove s).val) (o.succAbove s).val := by
    let j := o.succAbove s
    have ne : j.val≠o.val := fun eq => Fin.succAbove_ne o s (Fin.ext eq)
    have raw : p s=fullArcMarginal h g o.val ell y (sourceTrialLength m z j.val) j.val t := by
      change eventMarginal (bernoulliVectorWeight t _) (fun b => pivotArcHit h g o.val ell y j.val (bitCount b)) = _
      unfold eventMarginal fullArcMarginal mean
      apply sum_congr rfl
      intro b _
      simp [pivotArcHit,ne,mul_ite]
      rfl
    change p s*(1-p s)= _*_
    rw [raw]
  let V := fun s : Fin h => F (sourceTrialLength m z s.val) s.val
  have complete : (∑ s : Fin N, p s*(1-p s)) ≤ ∑ s : Fin h, V s := by
    rw [Fin.sum_univ_succAbove V o]
    simp only [eq]
    linarith only [pos (sourceTrialLength m z o.val) o.val]
  have both (s : ℕ) : F (sourceTrialLength m z s) s ≤ F m s+F (m+1) s := by
    unfold sourceTrialLength; split <;> linarith only [pos m s,pos (m+1) s]
  have per (k s : ℕ) : F k (s%g)= F k s := by
    simp [F,fullArcVar,fullArcMarginal,Nat.mod_add_mod]
  have bound (k : ℕ) := partial_nonnegative_period g h hg (F k) (pos k) (per k)
  have r (k : ℕ) : (∑ s ∈ range g, F k s) ≤ sqrt (2*(k:ℝ)*t) :=
    full_trace_shallow h g o.val ell y k t ht hg hc hl
  let D := sqrt (2*((m:ℝ)+1)*t)
  have first : sqrt (2*(m:ℝ)*t) ≤ D := sqrt_le_sqrt (by nlinarith only [ht.1])
  let a : ℝ := ((h/g:ℕ):ℝ)+1
  have ap : 0≤a := by dsimp [a]; positivity
  have b₁ := (bound m).trans (mul_le_mul_of_nonneg_left ((r m).trans first) ap)
  have b₂ := (bound (m+1)).trans (mul_le_mul_of_nonneg_left (r (m+1)) ap)
  simp only [Nat.cast_succ] at b₂
  have s := sum_le_sum (s:=range h) (fun s _ => both s)
  rw [sum_add_distrib] at s
  rw [Fin.sum_univ_eq_sum_range (fun s => F (sourceTrialLength m z s) s) h] at complete
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have twice : 2*a ≤ 4*(h:ℝ)/g := by
    apply (le_div_iff₀ gp).mpr
    have q : ((h/g:ℕ):ℝ)*g ≤ h := by exact_mod_cast Nat.div_mul_le_self h g
    dsimp [a]; nlinarith only [q,show (g:ℝ)≤h by exact_mod_cast desc]
  apply le_trans _ (mul_le_mul_of_nonneg_right twice (sqrt_nonneg _))
  change (∑ s : Fin N, p s*(1-p s)) ≤ 2*a*D
  linarith only [complete,s,b₁,b₂]

end Shellsort.JK
