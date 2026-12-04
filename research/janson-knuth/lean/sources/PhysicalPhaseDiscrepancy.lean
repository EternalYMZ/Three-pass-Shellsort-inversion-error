import BlockVariance

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

private theorem residue_count_unit (g j v : ℕ) (hg : 0<g) (hj : j<g) :
    |(residuePrefixCount g j v:ℝ)-(v:ℝ)/g| ≤ 1 := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have low : ((v/g:ℕ):ℝ) ≤ (v:ℝ)/g := (le_div_iff₀ gp).mpr (by exact_mod_cast Nat.div_mul_le_self v g)
  have high : (v:ℝ)/g≤((v/g:ℕ):ℝ)+1 := (div_le_iff₀ gp).mpr (by
    exact_mod_cast (Nat.lt_mul_div_succ v hg).le.trans_eq (Nat.mul_comm _ _))
  rw [residuePrefixCount_formula _ _ _ hg hj]; split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem shifted_source_count (h g j x d : ℕ) (hg : 0<g) (hj : j<g) :
    (∑ s ∈ range h, (sourcePrefixCount h g j (s+h*x) d:ℝ)) ≤ (h:ℝ)*d/g+2 := by
  have append (s : ℕ) : sourcePrefixCount h g j (s+h*x) d + sourcePrefixCount h g j s x =
      sourcePrefixCount h g j s (x+d) := by
    unfold sourcePrefixCount
    rw [sum_range_add,add_comm]
    apply congrArg₂ (·+·) rfl
    apply sum_congr rfl
    intro v _; rw [show s+h*x+h*v=s+h*(x+v) by ring]
  have total := sum_congr (s₁:=range h) rfl (fun s _ => append s)
  rw [sum_add_distrib,complete_prefix_count,complete_prefix_count] at total
  have rep : (∑ s ∈ range h, (sourcePrefixCount h g j (s+h*x) d:ℝ)) +
      (residuePrefixCount g j (h*x):ℝ) = residuePrefixCount g j (h*(x+d)) := by exact_mod_cast total
  have one := abs_le.mp (residue_count_unit g j (h*x) hg hj)
  have two := abs_le.mp (residue_count_unit g j (h*(x+d)) hg hj)
  push_cast at one two
  simp only [div_eq_mul_inv] at one two ⊢
  nlinarith only [one.1,two.2,rep]

private def rawArc (h g j ell s b : ℕ) : ℝ := arcHits h g j ell (s+h*b)

private theorem arc_displacement_sum (h g j ell x y : ℕ) (hg : 0<g) (hc : h.Coprime g) (hl : ell<g) :
    (∑ s ∈ range h, (rawArc h g j ell s x-rawArc h g j ell s y)^2) ≤
      2*(h:ℝ)*|(x:ℝ)-y|/g+4 := by
  have up (x d : ℕ) :
      (∑ s ∈ range h, (rawArc h g j ell s x-rawArc h g j ell s (x+d))^2)
        ≤ 2*(h:ℝ)*d/g+4 := by
    have each (s : ℕ) : (rawArc h g j ell s x-rawArc h g j ell s (x+d))^2 ≤
        (sourcePrefixCount h g (j%g) (s+h*x) d:ℝ) + sourcePrefixCount h g ((j+h*ell)%g) (s+h*x) d := by
      have a := arcHits_le_one h g j ell (s+h*x) hc hl
      have b := arcHits_le_one h g j ell (s+h*(x+d)) hc hl
      have step := sourcePrefixCount_arc_difference h g j ell (s+h*x) d
      rw [show s+h*x+h*d=s+h*(x+d) by ring] at step
      have a' : arcHits h g j ell (s+h*x)=0 ∨ arcHits h g j ell (s+h*x)=1 := by omega
      have b' : arcHits h g j ell (s+h*(x+d))=0 ∨ arcHits h g j ell (s+h*(x+d))=1 := by omega
      have st : (sourcePrefixCount h g (j%g) (s+h*x) d:ℝ)-sourcePrefixCount h g ((j+h*ell)%g) (s+h*x) d=
          (arcHits h g j ell (s+h*(x+d)):ℝ)-(arcHits h g j ell (s+h*x):ℝ) := by exact_mod_cast step
      unfold rawArc
      rcases a' with aa|aa <;> rcases b' with bb|bb <;> rw [aa,bb] at st ⊢ <;>
        push_cast at st ⊢ <;> linarith only [st,Nat.cast_nonneg (sourcePrefixCount h g (j%g) (s+h*x) d) (α:=ℝ),
          Nat.cast_nonneg (sourcePrefixCount h g ((j+h*ell)%g) (s+h*x) d) (α:=ℝ)]
    have s := sum_le_sum (s:=range h) (fun s _ => each s)
    rw [sum_add_distrib] at s
    have lo := shifted_source_count h g (j%g) x d hg (Nat.mod_lt _ hg)
    have hi := shifted_source_count h g ((j+h*ell)%g) x d hg (Nat.mod_lt _ hg)
    simp only [div_eq_mul_inv] at lo hi ⊢
    linarith only [s,lo,hi]
  rcases le_total x y with xy|yx
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xy
    simpa only [Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg d (α:=ℝ)),
      show (x:ℝ)-(x+d)= -(d:ℝ) by ring] using up x d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le yx
    have e := up y d
    simp only [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg d (α:=ℝ))]
    rw [show (∑ s ∈ range h, (rawArc h g j ell s (y+d) - rawArc h g j ell s y)^2) = _ from sum_congr rfl (fun s _ => (show (rawArc h g j ell s (y+d) - rawArc h g j ell s y)^2 = (rawArc h g j ell s y - rawArc h g j ell s (y+d))^2 by ring))]
    exact e

private theorem two_count_abs (k : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    let w := bernoulliVectorWeight t k
    (mean w fun x => mean w fun y => |(bitCount x:ℝ)-bitCount y|) ≤ sqrt (2*(k:ℝ)*t) := by
  let w := bernoulliVectorWeight t k
  let W := fun z : (Fin k→Bool)×(Fin k→Bool) => w z.1*w z.2
  have prod (F : (Fin k→Bool)×(Fin k→Bool)→ℝ) :
      mean W F = mean w (fun x => mean w (fun y => F (x,y))) := by
    simp [mean,W,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  have norm := bernoulliVectorWeight_sum t k
  have pos := bernoulliVectorWeight_nonneg t ht k
  have total : ∑ z, W z = 1 := by
    have e := prod (fun _ => 1)
    simp only [mean_const w norm] at e
    simpa [mean] using e
  let f := fun z : (Fin k→Bool)×(Fin k→Bool) => (bitCount z.1:ℝ)-bitCount z.2
  have s := phase_two_copy_square (bernoulliVectorWeight t k) (fun z => (bitCount z:ℝ)) norm
  rw [phase_bitCount_exact_variance] at s
  have moment : mean W (fun z => f z^2)=2*((k:ℝ)*t*(1-t)) := (prod _).trans s
  change (mean w fun x => mean w fun y => |f (x,y)|) ≤ _
  rw [←prod (fun z => |f z|)]
  apply absMean_le_of_second W f (fun z => mul_nonneg (pos _) (pos _)) total _ (sqrt_nonneg _)
  change mean W (fun z => f z^2) ≤ _
  rw [moment,Real.sq_sqrt (mul_nonneg (by positivity) ht.1)]
  nlinarith only [mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) (sq_nonneg t)]

private def rawVariance (h g j ell k s : ℕ) (t : ℝ) :=
  centeredSecond (bernoulliVectorWeight t k) (fun z => rawArc h g j ell s (bitCount z))

private theorem variance_sum_equal_length (h g j ell k : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1)
    (hg : 0<g) (hc : h.Coprime g) (hl : ell<g) :
    (∑ s ∈ range h, rawVariance h g j ell k s t) ≤ (h:ℝ)/g*sqrt (2*(k:ℝ)*t)+2 := by
  let w := bernoulliVectorWeight t k
  let F := fun s (z : Fin k→Bool) => rawArc h g j ell s (bitCount z)
  have norm := bernoulliVectorWeight_sum t k
  have pos := bernoulliVectorWeight_nonneg t ht k
  let V := ∑ s ∈ range h, rawVariance h g j ell k s t
  have right : (mean w fun x => mean w fun y => ∑ s ∈ range h, (F s x-F s y)^2)=2*V := by
    simp only [prefix_mean_finset_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    exact phase_two_copy_square w (F s) norm
  have point (x y : Fin k→Bool) : (∑ s ∈ range h, (F s x-F s y)^2) ≤
      (2*(h:ℝ)/g)*|(bitCount x:ℝ)-bitCount y|+4 := by
    have e := arc_displacement_sum h g j ell (bitCount x) (bitCount y) hg hc hl
    convert e using 1; ring
  have bound := phaseMean_mono w pos (fun x => phaseMean_mono w pos (point x))
  rw [right] at bound
  simp only [mean_add,mean_const w norm,phaseMean_scale] at bound
  have cost := mul_le_mul_of_nonneg_left (two_count_abs k t ht) (show 0≤2*(h:ℝ)/g by positivity)
  change V≤_
  dsimp only [w] at bound
  simp only [div_eq_mul_inv] at cost bound ⊢
  linarith only [bound,cost]

/-- The conditional physical variance has an additive two-endpoint error for each
of the two possible source lengths, uniformly in the order of the gaps. -/
theorem physical_variance_uniform {n N : ℕ} (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) (y : ℕ) :
    let p := fun s : Fin N => physicalHitProbability g ell i t y s
    (∑ s, p s*(1-p s)) ≤ 2*((N+1:ℕ):ℝ)/g * sqrt (2*(((n/(N+1):ℕ):ℝ)+1)*t)+4 := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let j := (o.val+h*y)%g
  let m := n/h
  let z := n%h
  let F := fun (k s : ℕ) => rawVariance h g j ell k s t
  let p := fun s : Fin N => physicalHitProbability g ell i t y s
  have pos (k s : ℕ) : 0≤F k s := sum_nonneg (fun b _ =>
    mul_nonneg (bernoulliVectorWeight_nonneg t ht k b) (sq_nonneg _))
  have eq (s : Fin N) : p s*(1-p s)=F (sourceTrialLength m z (o.succAbove s).val) (o.succAbove s).val := by
    let a := o.succAbove s
    let L := sourceTrialLength m z a.val
    let w := bernoulliVectorWeight t L
    let X := fun (b : Fin L→Bool) => rawArc h g j ell a.val (bitCount b)
    have ne : a.val≠o.val := fun e => Fin.succAbove_ne o s (Fin.ext e)
    have bit (b : Fin L→Bool) : (if pivotArcHit h g o.val ell y a.val (bitCount b) then (1:ℝ) else 0) = X b := by
      simpa only [phaseArcReward,ne,ite_false,X,rawArc,j] using
        phaseArcReward_eq_removed_endpoint h g o.val ell y a.val (bitCount b) hc hl
    have marginal : p s=mean w X := by
      change eventMarginal w (fun b => pivotArcHit h g o.val ell y a.val (bitCount b)) = _
      unfold eventMarginal mean
      apply sum_congr rfl
      intro b _
      rw [←bit]
      split <;> simp [*]
    have moment : secondMoment w X=mean w X := by
      unfold secondMoment mean
      apply sum_congr rfl
      intro b _
      rw [←bit]
      split <;> norm_num
    change p s*(1-p s)=centeredSecond w X
    rw [centeredSecond_identity w X (bernoulliVectorWeight_sum t L),moment,marginal]
    ring
  let V := fun s : Fin h => F (sourceTrialLength m z s.val) s.val
  have complete : (∑ s : Fin N, p s*(1-p s)) ≤ ∑ s : Fin h, V s := by
    rw [Fin.sum_univ_succAbove V o]
    simp only [eq]
    linarith only [pos (sourceTrialLength m z o.val) o.val]
  have both (s : ℕ) : F (sourceTrialLength m z s) s ≤ F m s+F (m+1) s := by
    unfold sourceTrialLength; split <;> linarith only [pos m s,pos (m+1) s]
  let D := sqrt (2*((m:ℝ)+1)*t)
  have first : sqrt (2*(m:ℝ)*t) ≤ D := sqrt_le_sqrt (by nlinarith only [ht.1])
  have bound (k : ℕ) : (∑ s ∈ range h,F k s) ≤ (h:ℝ)/g*sqrt (2*(k:ℝ)*t)+2 :=
    variance_sum_equal_length h g j ell k t ht hg hc hl
  have b₁ := (bound m).trans (add_le_add (mul_le_mul_of_nonneg_left first (by positivity : 0≤(h:ℝ)/g)) (le_refl 2))
  have b₂ := bound (m+1)
  simp only [Nat.cast_succ] at b₂
  have s := sum_le_sum (s:=range h) (fun s _ => both s)
  rw [sum_add_distrib] at s
  rw [Fin.sum_univ_eq_sum_range (fun s => F (sourceTrialLength m z s) s) h] at complete
  change (∑ s : Fin N, p s*(1-p s)) ≤ 2*(h:ℝ)/g*D+4
  change _ ≤ (h:ℝ)/g*D+2 at b₂
  simp only [div_eq_mul_inv] at b₁ b₂ ⊢
  linarith only [complete,s,b₁,b₂]

end Shellsort.JK
