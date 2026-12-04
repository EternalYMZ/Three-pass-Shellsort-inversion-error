import CoprimeActual
import CrossThresholdRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

def visitThird (M : ℝ) := 9+8*(12*M^2+2*M)

def pairVariance (H G j k m a b : ℕ) (t : ℝ) := referenceVisitVariance H G j m a t+referenceVisitVariance H G k m b t

def centeredVisit {H : ℕ} (G j k m a b : ℕ) (t : ℝ) (s : PhasePairSource H)
    (x : Fin (phasePairLength m a b s) → Bool) :=
    phasePairVisit G j k m a b s x-mean (phasePairWeight m a b t s) (phasePairVisit G j k m a b s)

def pairCentered (H G j k m a b : ℕ) (t : ℝ) :=
  mean (productWeight (phasePairWeight (h:=H) m a b t)) (fun z => |∑ s,centeredVisit G j k m a b t s (z s)|)

private theorem source_third_cap {H G j m : ℕ} (s R : ℕ) {t M : ℝ} (ht : t∈Set.Icc 0 1)
    (gp : 0<G) (hc : H.Coprime G) (hj : j<G) (clk : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    let l := sourceTrialLength m R s
    let w := bernoulliVectorWeight t l
    let f := fun x : Fin l → Bool => (sourcePrefixCount H G j s (bitCount x):ℝ)
    mean w (fun x => |f x-mean w f|^3)≤visitThird M := by
  let l := sourceTrialLength m R s
  have l0 : l≤m+1 := by dsimp [l,sourceTrialLength];split <;> omega
  have x : 0≤(l:ℝ)/(G:ℝ)^2 := by positivity
  have rat := (div_le_div_of_nonneg_right (by exact_mod_cast l0 : (l:ℝ)≤((m+1:ℕ):ℝ)) (sq_nonneg (G:ℝ))).trans (by simpa using clk)
  have gp' : (0:ℝ)<G := by exact_mod_cast gp
  have gr : (1:ℝ)≤G := by exact_mod_cast gp
  have g1 : 1≤(G:ℝ)^2 := by nlinarith only [gr,sq_nonneg ((G:ℝ)-1)]
  have upper := source_visit_third_centered_bound H G j s l t gp hc hj ht
  have eq : (12*(l:ℝ)^2+2*l)/(G:ℝ)^4=12*((l:ℝ)/G^2)^2+2*((l:ℝ)/G^2/G^2) := by field_simp
  apply upper.trans
  rw [mul_div_assoc,eq]
  dsimp [visitThird]
  linarith only [pow_le_pow_left₀ x rat 2,(div_le_self x g1).trans rat]

private theorem pair_third {H G j k m a b : ℕ} {t M : ℝ} (ht : t∈Set.Icc 0 1)
    (gp : 0<G) (hc : H.Coprime G) (hj : j<G) (hk : k<G) (clk : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    (∑ s : PhasePairSource H,mean (phasePairWeight m a b t s) (fun x => |centeredVisit G j k m a b t s x|^3))≤
      2*H*visitThird M := by
  have per (s : PhasePairSource H) : mean (phasePairWeight m a b t s) (fun x => |centeredVisit G j k m a b t s x|^3)≤visitThird M := by
    cases s with
    | inl i => exact source_third_cap i.val a ht gp hc hj clk
    | inr i =>
      let l := sourceTrialLength m b i.val
      let w := bernoulliVectorWeight t l
      let f := fun z : Fin l → Bool => (sourcePrefixCount H G k i.val (bitCount z):ℝ)
      change mean w (fun x => |-f x-mean w (fun z => -f z)|^3)≤_
      have eq : mean w (fun z => -f z)= -(mean w f) := by simp [mean,Finset.sum_neg_distrib]
      rw [eq]; simp only [neg_sub_neg,abs_sub_comm (mean w f)]
      exact source_third_cap i.val b ht gp hc hk clk
  apply (sum_le_sum (fun s _ => per s)).trans_eq
  simp only [sum_const,card_univ,PhasePairSource,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add];ring

theorem pair_centered_bounds {H G j k m a b : ℕ} {t M : ℝ} (ht : t∈Set.Icc 0 1)
    (gp : 0<G) (hc : H.Coprime G) (hj : j<G) (hk : k<G) (clk : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    let V := pairVariance H G j k m a b t
    let F := pairCentered H G j k m a b t
    0≤V ∧ 0≤F ∧ F≤sqrt V ∧ (0<V →
      |F-sqrt (2/π)*sqrt V|≤(2*Stein.errorConstant)*(2*H*visitThird M)/V) := by
  let w := phasePairWeight (h:=H) m a b t
  let X := centeredVisit (H:=H) G j k m a b t
  let P := productWeight w
  let f := fun (z : ∀ s,Fin (phasePairLength (h:=H) m a b s) → Bool) => ∑ s,X s (z s)
  have w0 s x : 0≤w s x := bernoulliVectorWeight_nonneg t ht _ _
  have w1 s : ∑ x,w s x=1 := bernoulliVectorWeight_sum t _
  have cent s : mean (w s) (X s)=0 := by
    unfold X centeredVisit;rw [mean_sub,mean_const _ (w1 s),sub_self]
  have var : (∑ s,mean (w s) (fun x => X s x^2))=pairVariance H G j k m a b t := phasePair_variance ..
  have vp : 0≤pairVariance H G j k m a b t := by rw [←var];exact sum_nonneg fun s _ => sum_nonneg fun x _ => mul_nonneg (w0 ..) (sq_nonneg _)
  have pf : 0≤pairCentered H G j k m a b t := sum_nonneg (fun z _ => mul_nonneg (productWeight_nonneg _ w0 z) (abs_nonneg _))
  have eq := productWeight_variance_sum w X w1
  have mu := productWeight_mean_sum w X w1
  simp only [cent,sum_const_zero] at mu
  simp only [centeredSecond,mu,cent,sub_zero] at eq
  have cs := absMean_le_of_second P f (productWeight_nonneg _ w0) (productWeight_sum _ w1)
    _ (sqrt_nonneg _) (show secondMoment P f≤(sqrt (pairVariance H G j k m a b t))^2 by
      rw [sq_sqrt vp];exact (eq.trans var).le)
  refine ⟨vp,pf,cs,fun pos => ?_⟩
  exact (Stein.normal_abs_variance w X w0 w1 cent var pos).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pair_third (a:=a) (b:=b) ht gp hc hj hk clk)
      (mul_nonneg (by norm_num) Stein.errorConstant_nonneg)) pos.le)

theorem pair_shift {H G j k m a b : ℕ} {t carry : ℝ} (ht : t∈Set.Icc 0 1)
    (gp : 0<G) (hj : j<G) (hk : k<G) (ha : a≤H) (hb : b≤H) (near : |(a:ℝ)-b|≤1) (ord : |carry|≤1) :
    |phasePairAbs H G j k m a b t carry-pairCentered H G j k m a b t|≤4 := by
  let w := phasePairWeight (h:=H) m a b t
  let f := phasePairVisit (h:=H) G j k m a b
  let c := (∑ s,mean (w s) (f s))+carry
  let F := fun (z : ∀ s, Fin (phasePairLength (h:=H) m a b s) → Bool) => ∑ s,centeredVisit G j k m a b t s (z s)
  have drift : |c|≤4 := by
    have aj := abs_le.mp (reference_visit_mean_near H G j m a t ht ha gp hj)
    have br := abs_le.mp (reference_visit_mean_near H G k m b t ht hb gp hk)
    have dt : |((a:ℝ)-b)*t/G|≤1 := by
      rw [abs_div,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (Nat.cast_nonneg G (α:=ℝ)),div_le_one (by exact_mod_cast gp)]
      have g1 : (1:ℝ)≤G := by exact_mod_cast gp
      exact (mul_le_mul near ht.2 ht.1 zero_le_one).trans (by simpa using g1)
    rw [show ((a:ℝ)-b)*t/G=(((H:ℝ)*m+a)*t/G)-(((H:ℝ)*m+b)*t/G) by ring] at dt
    dsimp only [c,w,f];rw [phasePair_mean,abs_le]
    constructor <;> linarith only [aj.1,aj.2,br.1,br.2,(abs_le.mp dt).1,(abs_le.mp dt).2,(abs_le.mp ord).1,(abs_le.mp ord).2]
  have shift := (phase_mean_abs_shift (productWeight w) F
    (productWeight_nonneg _ (fun s => bernoulliVectorWeight_nonneg t ht _))
    (productWeight_sum _ (fun s => bernoulliVectorWeight_sum t _)) c).trans drift
  have eq (z) : F z+c=(∑ s,f s (z s))+carry := by unfold F c centeredVisit w f;rw [sum_sub_distrib]; ring
  change |mean (productWeight w) (fun z => |(∑ s,f s (z s))+carry|)-mean (productWeight w) (fun z => |F z|)|≤4
  simpa only [eq] using shift

end Shellsort.F09.Rate
end