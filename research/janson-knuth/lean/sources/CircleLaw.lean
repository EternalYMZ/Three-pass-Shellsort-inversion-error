import TwoFirstCounts
import HalfArc
import TwoFirstEnergy

noncomputable section
namespace Shellsort.JK.Certified.TwoFirst
open Finset Shellsort.JK.TwoFirst
open scoped BigOperators

def bitIndicator (k : ℕ) (x : Cycle k) : ℝ := if x.val<k then 1 else 0
def shiftedMean (k l r : ℕ) (t : ℝ) (z : Cycle k) : ℝ :=
  F09Second.countAverage l t fun a => F09Second.countAverage r t fun b =>
    (circle k ((b:Cycle k)-a+z):ℝ)

theorem two_owner_means (k l r : ℕ) (t : ℝ) :
    pairMean k 0 l r t = shiftedMean k l r t 0 ∧
    pairMean k 1 l r t = shiftedMean k l r t 1 := by
  constructor
  · simp [pairMean,pairReward,shiftedMean]
  · have flip (a b : ℕ) : circle k ((a:Cycle k)-b-1) = circle k ((b:Cycle k)-a+1) := by
      rw [show (a:Cycle k)-b-1 = -((b:Cycle k)-a+1) by abel, circle_neg]
    simp [pairMean,pairReward,shiftedMean,flip]

private theorem count_linear (n : ℕ) (t a b : ℝ) (F G : ℕ → ℝ) :
    F09Second.countAverage n t (fun i => a*F i+b*G i) =
      a*F09Second.countAverage n t F + b*F09Second.countAverage n t G := by
  simp only [F09Second.countAverage, mean, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem shifted_left (k l r : ℕ) (t : ℝ) (z : Cycle k) :
    shiftedMean k (l+1) r t z = (1-t)*shiftedMean k l r t z+t*shiftedMean k l r t (z-1) := by
  unfold shiftedMean
  let F := fun (a : ℕ) => F09Second.countAverage r t fun b => (circle k ((b:Cycle k)-a+z):ℝ)
  have H := bernoulli_count_succ_mean t l F
  change F09Second.countAverage (l+1) t F =
    (1-t)*F09Second.countAverage l t F + t * _
  rw [show F09Second.countAverage (l+1) t F = _ from H]
  simp only [F, F09Second.countAverage, Nat.cast_add_one, show ∀ a b : Cycle k, b-(a+1)+z=b-a+(z-1) from
    fun _ _ => by abel]

theorem shifted_right (k l r : ℕ) (t : ℝ) (z : Cycle k) :
    shiftedMean k l (r+1) t z = (1-t)*shiftedMean k l r t z+t*shiftedMean k l r t (z+1) := by
  have e (a : ℕ) := bernoulli_count_succ_mean t r
    (fun b => (circle k ((b:Cycle k)-a+z):ℝ))
  have row (a : ℕ) : F09Second.countAverage (r+1) t (fun b => (circle k ((b:Cycle k)-a+z):ℝ)) =
      (1-t)*F09Second.countAverage r t (fun b => (circle k ((b:Cycle k)-a+z):ℝ))+
      t*F09Second.countAverage r t (fun b => (circle k ((b:Cycle k)-a+(z+1)):ℝ)) := by
    simpa only [F09Second.countAverage, Nat.cast_add_one,
      show ∀ b : Cycle k, b+1-a+z=b-a+(z+1) from fun _ => by abel] using e a
  unfold shiftedMean
  simp_rw [row]
  exact count_linear _ _ _ _ _ _

def smoothedBits (k m : ℕ) (t : ℝ) :=
  smooth (bernoulliVectorWeight t m) (fun u => (bitCount u : Cycle k)) (bitIndicator k)

theorem shifted_same (k m : ℕ) (t : ℝ) (z : Cycle k) :
    shiftedMean k m m t z = k - corr (smoothedBits k m t) z := by
  let p := bernoulliVectorWeight t m
  let d := fun u : Fin m → Bool => (bitCount u:Cycle k)
  let f := bitIndicator k
  have hp : ∑ u, p u = 1 := bernoulliVectorWeight_sum _ _
  have H := difference_corr p d f z
  have e (u v : Fin m → Bool) : (circle k (d v-d u+z):ℝ)=k - corr f (d v-d u+z) := by
    exact circle_indicator k _
  change (∑ u, p u*(∑ v, p v*(circle k (d v-d u+z):ℝ))) = (k:ℝ)-corr (smooth p d f) z
  simp_rw [e,mul_sub,sum_sub_distrib,←sum_mul,hp,one_mul]
  rw [← H]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, mul_sum, mul_assoc]

theorem shifted_neg (k m : ℕ) (t : ℝ) (z : Cycle k) :
    shiftedMean k m m t (-z) = shiftedMean k m m t z := by
  simp only [shifted_same, corr_neg]

def fairCost (k : ℕ) : ℝ := (k:ℝ)*(k+1)/(2*k+1)

theorem balanced_bounds (k m : ℕ) (t : ℝ) :
    shiftedMean k m m t 0 ≤ fairCost k ∧
    (shiftedMean k m m t 0+shiftedMean k m m t 1)/2 ≤ fairCost k := by
  let f := bitIndicator k
  have pk : (overlap k 0:ℝ) = k := by
    have e := circle_add_overlap k (0:Cycle k)
    simp [circle] at e
    exact_mod_cast e
  have mass : ∑ x, f x = k := by
    rw [← pk, overlap_indicator]
    apply sum_congr rfl
    intro x _
    dsimp only [f,bitIndicator]
    simp only [add_zero]
    split <;> norm_num
  have E := both_energies (bernoulliVectorWeight t m)
    (fun u => (bitCount u:Cycle k)) f (1:Cycle k) (bernoulliVectorWeight_sum t m)
  rw [mass] at E
  have card : Fintype.card (Cycle k) = 2*k+1 := ZMod.card _
  rw [card] at E
  change (k:ℝ)^2 ≤ ((2*k+1:ℕ):ℝ)*corr (smoothedBits k m t) 0 ∧
    (k:ℝ)^2 ≤ ((2*k+1:ℕ):ℝ)*((corr (smoothedBits k m t) 0 + corr (smoothedBits k m t) 1)/2) at E
  push_cast at E
  simp only [shifted_same,fairCost]
  constructor <;> apply (le_div_iff₀ (by positivity : (0:ℝ)<2*k+1)).mpr <;>
    nlinarith only [E.1,E.2]

/-- Array size 2(m+1), with the common Bernoulli difference removed first. -/
theorem equal_lengths_bound (k m : ℕ) (t : ℝ) :
    (m+1:ℝ)*pairMean k 0 m (m+1) t + (m+1:ℝ)*pairMean k 1 (m+1) m t ≤
      (2*(m+1:ℝ))*fairCost k := by
  rw [(two_owner_means _ _ _ _).1,(two_owner_means _ _ _ _).2,shifted_right,shifted_left]
  simp only [zero_add, sub_self]
  have b := mul_le_mul_of_nonneg_left (balanced_bounds k m t).2 (by positivity : (0:ℝ) ≤ 2*(m+1:ℝ))
  nlinarith only [b]

/-- Array size 2m+3. The extra long-source trial has a different conditional
law for the two possible owners, so the actual slot multiplicities appear here. -/
theorem ragged_lengths_bound (k m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (m+2:ℝ)*pairMean k 0 (m+1) (m+1) t +
    (m+1:ℝ)*pairMean k 1 (m+2) m t ≤ (2*m+3:ℝ)*fairCost k := by
  rw [(two_owner_means _ _ _ _).1,(two_owner_means _ _ _ _).2]
  rw [shifted_left k (m+1) m,shifted_left k m (m+1)]
  simp only [sub_self,zero_sub]
  rw [shifted_right,shifted_right,shifted_left,shifted_left]
  simp only [zero_add,sub_self,zero_sub,neg_add_cancel, shifted_neg]
  let C := shiftedMean k m m t 0
  let J := shiftedMean k m m t 1
  have b := balanced_bounds k m t
  have a1 := mul_le_mul_of_nonneg_left b.1 (sq_nonneg (1-2*t))
  have fac : (0:ℝ) ≤ 2*((m:ℝ)+1)+4*t*(1-t) := by
    have := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    nlinarith [Nat.cast_nonneg m (α:=ℝ)]
  have a2 := mul_le_mul_of_nonneg_left b.2 fac
  have tot := add_le_add a1 a2
  nlinarith only [tot]

end Shellsort.JK.Certified.TwoFirst
end
