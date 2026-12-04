import ParityBudget
import ShallowPhysical
import FirstConjecture

noncomputable section
namespace Shellsort.JK.Families.Parity
open Finset Real Shellsort.JK.FirstError Shellsort.JK.Certified.Parity
open scoped BigOperators Interval

def deficit (n h : ℕ) : ℝ :=
  n*psi h 2-uniformAverage (fun p : RankPlacement n =>
    (gapInsertionCost (gapSort (gapSort p h) 2) 1 (by decide) : ℝ))

/-- The actual threshold gain on a short interval of length h/(3200 n)
is proportional to √h for each marked position. -/
theorem short_parity_gain {n r : ℕ} (hn : 2*r+1<n) (hh : 14400≤2*r+1)
    (i : Fin n) (t : ℝ) (ht : t∈Set.Icc 0 (((2*r+1:ℕ):ℝ)/(3200*n))) :
    sqrt ((2*r+1:ℕ):ℝ)/20 ≤ referenceArc (2*r+1) 2 1-
      physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|) := by
  let h := 2*r+1
  let H : ℝ := h
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn' : H≤n := by dsimp only [H,h]; exact_mod_cast hn.le
  have H0 : 0≤H := Nat.cast_nonneg _
  have thick : (14400:ℝ)≤H := by dsimp only [H,h]; exact_mod_cast hh
  have sqrtH := sqrt_nonneg H
  have squareH := sq_sqrt H0
  have small : 3≤sqrt H/40 := by nlinarith only [sqrtH,squareH,thick]
  have ts := ht.2
  change t≤H/(3200*n) at ts
  have bound1 : H/(3200*n)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : h.Coprime 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have arc := (shallow_deviation_bounds (n:=n) (N:=2*r) (by omega) 2 1 i t
    ⟨ht.1,ts.trans bound1⟩ (by decide) hc (by decide)).2
  have floor : ((2*r+1)*1)/2=r := by omega
  simp only [deviation,floor] at arc
  have hL : H*((n/h:ℕ):ℝ)≤n := by
    dsimp only [H]
    exact_mod_cast (show h*(n/h)≤n by simpa [Nat.mul_comm] using Nat.div_mul_le_self n h)
  have ltH : ((2*r:ℕ):ℝ) ≤ H := by dsimp only [H]; exact_mod_cast (show 2*r≤h by omega)
  have nl := mul_le_mul_of_nonneg_right ltH (by positivity : 0≤((n/h:ℕ):ℝ)+1)
  have coeff : ((2*r:ℕ):ℝ)*(((n/h:ℕ):ℝ)+1)≤2*n := by linarith only [nl,hL,hn']
  have prod := mul_le_mul_of_nonneg_right coeff ht.1
  have tb := (le_div_iff₀ (by positivity : (0:ℝ)<3200*n)).mp ts
  have rad : sqrt (((2*r:ℕ):ℝ)*(((n/h:ℕ):ℝ)+1)*t)≤sqrt H/40 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith only [squareH,tb,prod]⟩
  have psiLo := psi_sqrt_lower (h:=h) (g:=2) (by omega) (by decide)
  have ref : sqrt H/10≤referenceArc h 2 1 := by
    have widths : (range 2).erase 0 = {1} := by decide
    simp only [psi,widths,sum_singleton,Nat.cast_ofNat] at psiLo
    change 2*sqrt H/40 ≤ _ at psiLo
    linarith only [psiLo]
  change sqrt H/20≤referenceArc h 2 1-_
  change _-referenceArc h 2 1≤sqrt (((2*r:ℕ):ℝ)*(((n/h:ℕ):ℝ)+1)*t)+3-referenceArc h 2 1 at arc
  linarith only [arc,rad,small,ref]

/-- Uniform absolute constants, valid at every input length beyond the
odd first gap. -/
theorem parity_order {n r : ℕ} (hn : 2*r+1<n) (hh : 14400≤2*r+1) :
    ((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ)/128000 ≤ deficit n (2*r+1) ∧
    deficit n (2*r+1) ≤ (4*π^2/sqrt 3)*((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ) := by
  let h := 2*r+1
  let H : ℝ := h
  let b := H/(3200*(n:ℝ))
  let A (i : Fin n) (t : ℝ) := physicalArcAtThreshold (2*r) 2 1 i t (fun k => |(k:ℝ)-r|)
  let F (t : ℝ) := (n:ℝ)*referenceArc h 2 1-∑ i,A i t
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0≤H := Nat.cast_nonneg _
  have hn' : H≤n := by dsimp only [H,h]; exact_mod_cast hn.le
  have b0 : 0≤b := by dsimp [b]; positivity
  have b1 : b≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have cA (i : Fin n) : Continuous (A i) := physical_arc_continuous r i
  have cS : Continuous (fun t => ∑ i,A i t) := continuous_finsetSum _ (fun i _ => cA i)
  have cF : Continuous F := continuous_const.sub cS
  have low (t : ℝ) (ht : t∈Set.Icc (0:ℝ) b) : n*(sqrt H/20)≤F t := by
    have bound := sum_le_sum (s:=univ) (fun i _ => short_parity_gain hn hh i t ht)
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using bound
  have right : 0≤∫ t in b..1,F t := by
    apply intervalIntegral.integral_nonneg b1
    intro t ht
    exact sub_nonneg.mpr (odd_two_arc_bound n r t ⟨b0.trans ht.1,ht.2⟩)
  have full : b*(n*(sqrt H/20)) ≤ ∫ t in (0:ℝ)..1,F t := by
    have lo := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) b0
      intervalIntegrable_const (cF.intervalIntegrable 0 b) low
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lo
    rw [←intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable 0 b) (cF.intervalIntegrable b 1)]
    linarith only [lo,right]
  have integrated : (∑ i : Fin n, observedArc h 2 1 i) = ∫ t in (0:ℝ)..1, ∑ i,A i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (cA i).intervalIntegrable 0 1)]
    apply sum_congr rfl
    intro i _
    unfold observedArc
    rw [show h*1/2=r by dsimp [h]; omega]
    exact uniform_arc_physical_integral (2*r) 2 1 i (fun k => |(k:ℝ)-r|)
  have hc : h.Coprime 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have hpos : 0<h := Nat.succ_pos _
  have e := two_mul_lastCost_error (n:=n) (h:=h) (g:=2) hpos (by decide) hc
  have widths : (range 2).erase 0={1} := by decide
  simp only [widths,sum_singleton,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  dsimp only [F] at full
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (cS.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,one_smul,←integrated] at full
  have nb : b*(n*(sqrt H/20))=H*sqrt H/64000 := by dsimp only [b]; field_simp; ring
  rw [nb] at full
  change H*sqrt H/128000 ≤ deficit n h ∧ deficit n h ≤ (4*π^2/sqrt 3)*H*sqrt H
  constructor
  · unfold deficit; linarith only [e,full]
  · have up := (first_conjecture (n:=n) hpos (by decide : 0<2) hc).2
    have lo := (abs_le.mp up).1
    dsimp only [deficit,H]
    push_cast at lo
    have rat : π^2/(2*sqrt 3)*2^3=4*π^2/sqrt 3 := by ring
    rw [rat] at lo
    linarith only [lo]

/-- The absolute two-sided estimate extends to every legal odd first gap,
including h=3, with the same constants for all array lengths. -/
theorem parity_order_all {n r : ℕ} (hr : 1≤r) (hn : 2*r+1<n) :
    ((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ)/110592000 ≤ deficit n (2*r+1) ∧
    deficit n (2*r+1) ≤ (4*π^2/sqrt 3)*((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ) := by
  let h := 2*r+1
  let H : ℝ := h
  have h0 : 0≤H := Nat.cast_nonneg _
  have hp := mul_nonneg h0 (sqrt_nonneg H)
  by_cases large : 14400≤2*r+1
  · have ord := parity_order hn large
    change H*sqrt H/128000≤deficit n h ∧ _ at ord
    exact ⟨(by linarith only [ord.1,hp] : H*sqrt H/110592000≤deficit n h),ord.2⟩
  have tiny : (1:ℝ)/64≤deficit n h := by
    by_cases one : r=1
    · subst r
      change (1:ℝ)/64≤deficit n 3
      unfold deficit
      rw [ThreeTwo.deficit_exact]
      have op : 0<(4:ℝ)*(2*(ThreeTwo.pairs n:ℝ)+1) := by positivity
      apply (le_div_iff₀ op).mpr
      have bound : 2*ThreeTwo.pairs n+1≤16*ThreeTwo.outstanding n := by
        unfold ThreeTwo.pairs ThreeTwo.outstanding
        split <;> split <;> omega
      have v : 2*(ThreeTwo.pairs n:ℝ)+1≤16*(ThreeTwo.outstanding n:ℝ) := by exact_mod_cast bound
      linarith only [v]
    · exact uniform_deficit (by omega) (by omega)
  have msmall : H≤14400 := by dsimp only [H,h]; exact_mod_cast (show 2*r+1≤14400 by omega)
  have root : sqrt H≤120 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith only [msmall]⟩
  have prod := mul_le_mul msmall root (sqrt_nonneg H) (by norm_num)
  have gain : H*sqrt H/110592000≤deficit n h := by linarith only [prod,tiny]
  refine ⟨gain,?_⟩
  have hc : h.Coprime 2 := Nat.coprime_two_right.mpr ⟨r,rfl⟩
  have hpos : 0<h := Nat.succ_pos _
  have up := (abs_le.mp (first_conjecture (n:=n) hpos (by decide : 0<2) hc).2).1
  change deficit n h≤(4*π^2/sqrt 3)*h*sqrt h
  unfold deficit
  push_cast at up
  have rat : π^2/(2*sqrt 3)*2^3=4*π^2/sqrt 3 := by ring
  rw [rat] at up
  change -(4*π^2/sqrt 3*(h:ℝ)*sqrt h)≤_ at up
  linarith only [up]

/-- The parity proposition for the executed permutation cost, with its
unique positive-length equality and a uniform two-sided order bound. -/
theorem parity_proposition {n r : ℕ} (hn : 0<n) (hr : 1≤r) :
    0≤deficit n (2*r+1) ∧
    (deficit n (2*r+1)=0 ↔ n=2 ∧ 2*r+1=3) ∧
    (¬(n=2 ∧ 2*r+1=3) → 0<deficit n (2*r+1)) ∧
    (2*r+1<n →
      ((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ)/110592000 ≤ deficit n (2*r+1) ∧
      deficit n (2*r+1) ≤ (4*π^2/sqrt 3)*((2*r+1:ℕ):ℝ)*sqrt ((2*r+1:ℕ):ℝ)) := by
  have sign := sub_nonneg.mpr (sign_odd_two n r)
  have eq : deficit n (2*r+1)=0 ↔ n=2 ∧ 2*r+1=3 := by
    rw [deficit,sub_eq_zero,eq_comm,equality_odd_two hn hr]
    omega
  exact ⟨sign,eq,fun h => lt_of_le_of_ne sign (fun z => h (eq.mp z.symm)),parity_order_all hr⟩

end Shellsort.JK.Families.Parity
end