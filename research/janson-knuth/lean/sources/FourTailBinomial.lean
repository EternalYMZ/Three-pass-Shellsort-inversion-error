import FourEmbedding
import G3Test

noncomputable section
namespace Shellsort.JK.ThreePhase

theorem fair_tail_four_strict (m k : ℕ) (hk : 1≤k) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    actualFourTest m t (G3.absoluteCost (3*k-3) k) <
      (4*(m:ℝ)+2)*fairFourTest (G3.absoluteCost (3*k-3) k) := by
  let f := G3.absoluteCost (3*k-3) k
  have quad : delta2 f=2*G3.mass (3*k-3) (k-1) := G3.cost_curvature _ _ hk (by omega)
  have third : delta3 f = -(2*G3.mass (3*k-3) (k-1))/((2:ℝ)*k-1) := G3.cost_third hk
  have slope : delta1 f = 1-2*G3.lowerTail (3*k-3) k := by
    have x:=G3.cost_slope (3*k-3) k 0 (by omega)
    simpa only [delta1,f,Nat.sub_zero,Nat.zero_add] using x
  have atom : 0<G3.mass (3*k-3) (k-1) := by
    unfold G3.mass G3.binWeight
    have p := Nat.choose_pos (n:=3*k-3) (k:=k-1) (by omega)
    positivity
  have hb : 0<delta2 f := by rw [quad]; positivity
  have kpos : (1:ℝ) ≤ k := by exact_mod_cast hk
  let s := 1/((2:ℝ)*k-1)
  have den : 0 < (2:ℝ)*k-1 := by linarith
  have thre : delta3 f = -s*delta2 f := by rw [third,quad]; dsimp [s]; ring
  by_cases one : k=1
  · subst k
    have slopes : delta1 f = -1 ∧ delta2 f = 2 := by
      norm_num [delta1,delta2,f,G3.absoluteCost,G3.mass,G3.binWeight,Finset.sum_range_succ]
    apply four_slopes_strict m ht f (s:=s) (by norm_num [s]) hb thre
    norm_num [s,slopes.1,slopes.2]
  · have s1 : s≤1/3 := by
      dsimp [s]
      apply (div_le_iff₀ den).mpr
      have kr : (2:ℝ) ≤ k := by exact_mod_cast (show 2≤k by omega)
      linarith
    have lin : -(2/3)*delta2 f<delta1 f := by
      rw [slope,quad]
      exact G3.residual_slope hk
    exact four_binomial_slopes m ht f (s:=s) (by dsimp [s]; positivity) s1 hb thre lin

theorem large_four_binomial_strict {n k a : ℕ} (ha : a<k) (rem : n%(3*k+1)=3*a+2)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    embeddedTest n (3*k+1) (fourIndex k a ha) t (G3.absoluteCost (3*k-3) k) <
      (4*((n/(3*k+1):ℕ):ℝ)+2)*fairFourTest (G3.absoluteCost (3*k-3) k) := by
  rw [embedded_four_eq ha rem]
  exact fair_tail_four_strict _ k (by omega) ht

end Shellsort.JK.ThreePhase
end
