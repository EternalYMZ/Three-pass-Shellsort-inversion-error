import ParitySlope

noncomputable section
open scoped BigOperators Interval
open Finset
namespace Shellsort.JK.Families.Parity
open Shellsort.JK.Certified.Parity

/-- Each nonowner's bit can change with probability at most its chain length
times the threshold. The lengths of all chains together are exactly n. -/
theorem physical_arc_change {n : ℕ} (r : ℕ) (i : Fin n) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) :
    physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|) -
      physicalArcAtThreshold (2*r) 2 1 i 0 (fun k => |(k:ℝ)-r|) ≤ (n:ℝ)*t := by
  let h := 2*r+1
  let o := (positionChainEquiv n h (Nat.succ_pos _) i).1
  let p (s : Fin (2*r)) := black n h (o.succAbove s).val t
  let q (s : Fin (2*r)) := black n h (o.succAbove s).val 0
  let L (s : Fin (2*r)) := lengthAt n h (o.succAbove s).val
  have diff := shifted_product_difference p q
    (fun j => black_mem n h _ t ht)
    (fun j => black_mem n h _ 0 (Set.left_mem_Icc.mpr zero_le_one)) 0
  have re : ((2*r:ℕ):ℝ)/2=r := by push_cast;ring
  rw [tupleFull_as_abs,tupleFull_as_abs,re] at diff
  have lens := sum_lengths n h (Nat.succ_pos _)
  rw [Fin.sum_univ_succAbove _ o] at lens
  have small : (∑ s : Fin (2*r), L s) ≤ n := by
    change (∑ s : Fin (2*r), lengthAt n h (o.succAbove s).val) ≤ n
    omega
  have cast : (∑ s : Fin (2*r), (L s:ℝ)) ≤ n := by exact_mod_cast small
  have bd : ∑ s, |p s-q s| ≤ (n:ℝ)*t := calc
    _ ≤ ∑ s : Fin (2*r), (L s:ℝ)*t :=
      Finset.sum_le_sum (fun s _ => black_change n h (o.succAbove s).val ht)
    _ = (∑ s : Fin (2*r), (L s:ℝ))*t := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right cast ht.1
  rw [physicalArcAtThreshold_odd_two,physicalArcAtThreshold_odd_two]
  change mean (productWeight (fun s => bernoulliWeight (p s))) (fun z => |(bitCount z:ℝ)-r|) -
      mean (productWeight (fun s => bernoulliWeight (q s))) (fun z => |(bitCount z:ℝ)-r|) ≤ (n:ℝ)*t
  linarith

/-- The total conditional score grows by at most n² times the threshold. -/
theorem total_arc_change (n r : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)) -
    (∑ i : Fin n, physicalArcAtThreshold (2*r) 2 1 i 0 (fun k => |(k:ℝ)-r|)) ≤
      (n:ℝ)^2*t := by
  rw [←Finset.sum_sub_distrib]
  calc _ ≤ ∑ _i : Fin n, (n:ℝ)*t := Finset.sum_le_sum (fun i _ => physical_arc_change r i ht)
       _ = (n:ℝ)^2*t := by simp [nsmul_eq_mul]; ring

/-- A uniform, explicit gap between the Janson--Knuth reference and the actual
mean for every positive length and every odd first gap at least five. -/
theorem uniform_deficit {n r : ℕ} (hn : 0<n) (hr : 2≤r) :
    (1:ℝ)/64 ≤ n*psi (2*r+1) 2 -
      uniformAverage (fun p : RankPlacement n =>
        (gapInsertionCost (gapSort (gapSort p (2*r+1)) 2) 1 (by decide) : ℝ)) := by
  let arc (i : Fin n) (t : ℝ) := physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)
  let S (t : ℝ) := ∑ i, arc i t
  let R := (n:ℝ)*referenceArc (2*r+1) 2 1
  let gap (t : ℝ) := R-S t
  have cont (i : Fin n) : Continuous (arc i) := physical_arc_continuous r i
  have contS : Continuous S := by dsimp [S]; fun_prop
  have contG : Continuous gap := continuous_const.sub contS
  have integrated : (∑ i : Fin n, observedArc (2*r+1) 2 1 i) = ∫ t : ℝ in 0..1, S t := by
    dsimp only [S]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable 0 1)]
    apply sum_congr rfl
    intro i _
    unfold observedArc
    rw [show (2*r+1)*1/2=r by omega]
    exact uniform_arc_physical_integral (2*r) 2 1 i (fun k => |(k:ℝ)-r|)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ref := mul_le_mul_of_nonneg_left (three_quarters_le_reference hr) hn'.le
  have endpoint : (n:ℝ)/4 ≤ gap 0 := by
    have bd := arc_endpoint_half n r
    change S 0 ≤ (n:ℝ)/2 at bd
    dsimp only [gap,R]
    linarith
  have slope (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : (n:ℝ)/4-(n:ℝ)^2*t ≤ gap t := by
    have change := total_arc_change n r ht
    change S t-S 0 ≤ (n:ℝ)^2*t at change
    dsimp only [gap] at endpoint ⊢
    linarith
  let b : ℝ := 1/(4*(n:ℝ))
  have hb : 0≤b := by dsimp [b]; positivity
  have bn : b≤1 := by
    have one : 1≤(n:ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr (by linarith)
  have integral_line : (∫ t : ℝ in 0..b, (n:ℝ)/4-(n:ℝ)^2*t) = (1:ℝ)/32 := by
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => (n:ℝ)/4) (g:=fun t : ℝ => (n:ℝ)^2*t)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    simp only [sub_zero,zero_pow (by decide : 2≠0),smul_eq_mul]
    dsimp only [b]
    field_simp
    ring
  have within : (∫ t : ℝ in 0..b, (n:ℝ)/4-(n:ℝ)^2*t) ≤ ∫ t in 0..b, gap t := by
    apply intervalIntegral.integral_mono_on hb (Continuous.intervalIntegrable (by fun_prop) _ _)
      (contG.intervalIntegrable _ _)
    intro t ht
    exact slope t ⟨ht.1,ht.2.trans bn⟩
  have tail : 0 ≤ ∫ t in b..1, gap t := by
    apply intervalIntegral.integral_nonneg bn
    intro t ht
    exact sub_nonneg.mpr (odd_two_arc_bound n r t ⟨hb.trans ht.1,ht.2⟩)
  have full : (1:ℝ)/32 ≤ ∫ t in 0..1, gap t := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (contG.intervalIntegrable 0 b)
      (contG.intervalIntegrable b 1)]
    linarith
  have integral_gap : (∫ t in (0:ℝ)..1, gap t) = R-∑ i : Fin n, observedArc (2*r+1) 2 1 i := by
    rw [integrated]
    dsimp only [gap]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (contS.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp
  rw [integral_gap] at full
  have odd : Nat.Coprime (2*r+1) 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have e := two_mul_lastCost_error (n:=n) (h:=2*r+1) (g:=2) (by omega) (by decide) odd
  have widths : (range 2).erase 0 = {1} := by decide
  simp only [widths,sum_singleton,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  dsimp only [R] at full
  linarith

end Shellsort.JK.Families.Parity
end
