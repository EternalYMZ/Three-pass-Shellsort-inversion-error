import BlockRate

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real
open scoped BigOperators

private theorem mixture_error {S K A B h r E eps : ℝ} (hp : 0<h) (r0 : 0≤r) (r1 : r≤h)
    (err : |S-((h-r)*A+r*B)| ≤ E) (a : |A-K|≤eps) (b : |B-K|≤eps) :
    |S/h-K|≤eps+E/h := by
  rw [show S/h-K=(S-h*K)/h by field_simp,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have identity : S-h*K = (S-((h-r)*A+r*B))+((h-r)*(A-K)+r*(B-K)) := by ring
  rw [identity]
  have t := abs_add_le (S-((h-r)*A+r*B)) ((h-r)*(A-K)+r*(B-K))
  have u := abs_add_le ((h-r)*(A-K)) (r*(B-K))
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr r1),abs_of_nonneg r0] at u
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [t,u,err,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr r1),mul_le_mul_of_nonneg_left b r0]

/-- True owner-conditioned arc variance, uniformly in every pivot, phase,
threshold and admissible long-prefix remainder. -/
theorem physical_arc_error {h g m rem ell : ℕ} (o : Fin h) (y : ℕ) (hg : 0<g)
    (hc : h.Coprime g) (hl : ell≤g) (hr : rem≤h) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |sourceArcVariance h g m rem ell o t y / h - V ((m:ℝ)/g^2*v t) ((ell:ℝ)/g)| ≤
      (2/π^2)*((9*π^2+1)/g)+(3*(g:ℝ)+1)/(4*h) := by
  have hp : 0<(h:ℝ) := by exact_mod_cast Fin.pos o
  have mix := actual_arc_mixed_variance_error h g m rem ell o t y hg hr ht
  have A := arc_block_error (m:=m) h o.val ell y hg hc hl false ht
  have B := arc_block_error (m:=m) h o.val ell y hg hc hl true ht
  have lower := mixture_error hp (Nat.cast_nonneg rem) (by exact_mod_cast hr) mix A B
  convert lower using 1; ring

def referenceError (g h m : ℕ) : ℝ :=
    1/(g:ℝ)^2+1/(2*π^2)*((9*π^2+1)/g)+3*g*(1+2*((m+1:ℕ):ℝ)/g^2)/h

/-- Complete reference-field variance in a physical residue class. Length
m+1 is compared to the same heat clock m/g² as length m. -/
theorem physical_visit_error {h g j m rem : ℕ} (hp : 0<h) (hg : 0<g) (hc : h.Coprime g)
    (hj : j<g) (hr : rem≤h) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |referenceVisitVariance h g j m rem t/h-((m:ℝ)/g^2*v t+W ((m:ℝ)/g^2*v t))| ≤ referenceError g h m := by
  let F := fun M s => centeredSecond (bernoulliVectorWeight t M)
    (fun x => (sourcePrefixCount h g j s (bitCount x):ℝ))
  let C := 1+2*((m+1:ℕ):ℝ)/(g:ℝ)^2
  have per (M s : ℕ) : F M (s%g)=F M s := by simp [F,sourcePrefixCount,Nat.mod_add_mod]
  have cap (M s : ℕ) (hm : M≤m+1) : 0≤F M s ∧ F M s≤C := by
    refine ⟨centeredSecond_nonneg _ _ (bernoulliVectorWeight_nonneg _ ht _),?_⟩
    apply (source_visit_variance_bound h g j s M t hg hc hj ht).trans
    dsimp [C]; gcongr
  have mix := mixed_phase_error g h rem hg hr (F m) (F (m+1)) C (per _) (per _)
    (fun s => cap m s (by omega)) (fun s => cap (m+1) s le_rfl)
  have expand (s : ℕ) : F (sourceTrialLength m rem s) s=if s<rem then F (m+1) s else F m s := by
    unfold sourceTrialLength; split <;> rfl
  have A := visit_block_error (m:=m) h j 0 hg hc hj false ht
  have B := visit_block_error (m:=m) h j 0 hg hc hj true ht
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_add] at A B
  change |(∑ s : Fin g,F m s.val)/g-_|≤_ at A
  change |(∑ s : Fin g,F (m+1) s.val)/g-_|≤_ at B
  rw [Fin.sum_univ_eq_sum_range] at A B
  have r := mixture_error (h:=(h:ℝ)) (by exact_mod_cast hp) (Nat.cast_nonneg rem)
    (by exact_mod_cast hr) mix A B
  change |(∑ s ∈ range h,F (sourceTrialLength m rem s) s)/h-_|≤_
  simpa only [expand,referenceError,C] using r

/-- The two classes may have different physical remainders, and the two
target phases may be arbitrary. Their independent difference has the sum
of the two variance estimates. -/
theorem two_class_variance_error {h g m j k a b : ℕ} (hp : 0<h) (hg : 0<g) (hc : h.Coprime g)
    (hj : j<g) (hk : k<g) (ha : a≤h) (hb : b≤h) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    |(referenceVisitVariance h g j m a t+referenceVisitVariance h g k m b t)/h-
      2*((m:ℝ)/g^2*v t+W ((m:ℝ)/g^2*v t))| ≤ 2*referenceError g h m := by
  have A := physical_visit_error (m:=m) hp hg hc hj ha ht
  have B := physical_visit_error (m:=m) hp hg hc hk hb ht
  rw [add_div,two_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith)

end Shellsort.F09.Rate
end
