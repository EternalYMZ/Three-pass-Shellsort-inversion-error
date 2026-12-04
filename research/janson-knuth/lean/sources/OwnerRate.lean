import LastAssembly
import Shellsort.F09PhasePhysicalCross
import Shellsort.F09PhaseIntegrationSameLimit

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

private theorem mean_close {α : Type*} [Fintype α] {w f : α → ℝ} {k E : ℝ}
    (p : ∀ a,0≤w a) (s : ∑ a,w a=1) (h : ∀ a,|f a-k|≤E) : |mean w f-k|≤E := by
  have a := phase_abs_mean_diff w f (fun _ => k) p
  have b := phaseMean_mono w p h
  simpa only [mean_const w s] using a.trans b

/-- Different original tags can select any observed short/long class or arc end. -/
theorem same_tag_error {n d H G ell : ℕ} (dp : 0<d) (hp : 0<H) (gp : 0<G)
    (cop : H.Coprime G) (el : ell<G) (i : Fin n) {t : ℝ} (ht : t∈Set.Icc 0 1)
    (K E : ℝ)
    (localErr : ∀ r≤H, ∀ (o : Fin H) y,
      |sameArcMean H G (n/(d*H)) r ell o y t - K|≤E) :
    |targetClassPhaseMean n d H G ell 0 i t - K|≤E := by
  rw [targetClassPhaseMean_same _ _ _ _ dp hp gp cop el]
  exact mean_close (sourceCoordinateWeight_nonneg _ _ _ _ ht _) (sourceCoordinateWeight_sum ..)
    (fun _ => localErr _ (classRem_le (Nat.mod_lt _ (Nat.mul_pos dp hp))) ..)

def ownerError (H G m : ℕ) := (1+(1+2*sqrt ((m+1:ℕ):ℝ))/G)/sqrt H

/-- Replacing one actual pinned pivot by its independent reference field
costs at most ownerError, also when the observed owner selects targets and carry. -/
theorem cross_tag_error {n d H G : ℕ} (dp : 0<d) (hp : 0<H) (gp : 0<G) (cop : H.Coprime G)
    (ell : ℕ) (i : Fin n) (off : Fin d) (nz : off.val≠0) {t : ℝ} (ht : t∈Set.Icc 0 1)
    (K E : ℝ)
    (localErr : ∀ a≤H, ∀ b≤H, |(a:ℝ)-b|≤1 → ∀ j<G, ∀ k<G, ∀ carry : ℝ, |carry|≤1 →
      |phasePairAbs H G j k (n/(d*H)) a b t carry/sqrt H-K|≤E) :
    |targetClassPhaseMean n d H G ell off.val i t-K|≤ownerError H G (n/(d*H))+E := by
  let h := d*H
  let R := n%h
  let m := n/h
  let co := positionChainEquiv n h (Nat.mul_pos dp hp) i
  let c : Fin d := ⟨i.val%d,Nat.mod_lt _ dp⟩
  let k : Fin d := ⟨(i.val+off.val)%d,Nat.mod_lt _ dp⟩
  let o := tagReducedOwner d H dp hp i
  let a := classRem R d c.val
  let b := classRem R d k.val
  let L := sourceTrialLength m R co.1.val
  let w := bernoulliVectorWeight t L
  let y := fun u => ownerBitCount co.2 u
  let j := fun u => (o.val+H*y u)%G
  let r := fun u => (j u+H*ell)%G
  let carry := fun u => if d*r u+k.val<d*j u+c.val then (1:ℝ) else 0
  let ref := fun u => phasePairAbs H G (j u) (r u) m a b t (carry u)
  let pin := fun u => phasePairPinnedAbs H G (j u) (r u) m a b o (y u) t (carry u)
  have own : classEmb H c o=co.1 := by
    apply Fin.ext
    change d*((i.val%(d*H))/d)+(i.val%d)=i.val%(d*H)
    rw [← Nat.mod_mod_of_dvd i.val (dvd_mul_right d H),Nat.add_comm]
    exact Nat.mod_add_div _ _
  have len : L=sourceTrialLength m a o.val := by
    dsimp only [L]; rw [←own]; exact classEmb_length n H c o
  have Rb : R<d*H := Nat.mod_lt _ (Nat.mul_pos dp hp)
  have near : |(a:ℝ)-b|≤1 := by
    dsimp only [a,b,classRem,sourceTrialLength]
    split <;> split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have ord (u : Fin L → Bool) : |carry u|≤1 := by dsimp only [carry]; split <;> norm_num
  have one := phase_owner_averaged_error H G m a b o co.2 len j r carry t ht gp cop
    (fun _ => Nat.mod_lt _ gp)
  change |mean w pin-mean w ref|≤1+(1+2*sqrt L)/G at one
  have refErr := mean_close (f:=fun u => ref u/sqrt H)
    (bernoulliVectorWeight_nonneg t ht L) (bernoulliVectorWeight_sum t L)
    (fun u => localErr _ (classRem_le Rb) _ (classRem_le Rb) near _
      (Nat.mod_lt _ gp) _ (Nat.mod_lt _ gp) _ (ord u))
  rw [phaseMean_div] at refErr
  rw [targetClassPhaseMean_cross _ _ _ _ dp hp gp _ off nz]
  change |mean w pin/sqrt H-K|≤_
  apply (abs_sub_le _ (mean w ref/sqrt H) _).trans (add_le_add _ refErr)
  rw [←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply (div_le_div_of_nonneg_right one (sqrt_nonneg _)).trans
  dsimp only [ownerError]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have lenhi : L≤m+1 := by dsimp only [L,sourceTrialLength]; split <;> omega
  gcongr

/-- In a bounded heat window the owner correction has the required H^(-1/2) scale. -/
theorem owner_error_window {H G m : ℕ} (gp : 0<G) {M : ℝ}
    (clock : ((m+1:ℕ):ℝ)/(G:ℝ)^2≤M) :
    ownerError H G m ≤ (2+2*sqrt M)/sqrt H := by
  have g1 : (1:ℝ)≤G := by exact_mod_cast gp
  have gpos : (0:ℝ)<G := by exact_mod_cast gp
  have r := sqrt_le_sqrt clock
  rw [sqrt_div (Nat.cast_nonneg _),sqrt_sq gpos.le] at r
  have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) g1
  dsimp only [ownerError]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [add_div,mul_div_assoc]
  rw [div_one] at b
  linarith

end Shellsort.F09.Rate
end