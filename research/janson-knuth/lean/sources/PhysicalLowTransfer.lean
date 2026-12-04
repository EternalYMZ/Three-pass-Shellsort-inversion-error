import PhysicalLowSource
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset Set Shellsort.JK.Mode Shellsort.JK.Abel
open scoped BigOperators
variable {n N g : ℕ} [NeZero g]

private theorem curvature_range (f : ℕ → ℝ) {B : ℝ} (h : ∀ k,f k∈Set.Icc 0 B) (j : ℕ) :
    |f j-2*f (j+1)+f (j+2)|≤2*B := by
  have u := h j
  have v := h (j+1)
  have w := h (j+2)
  exact abs_le.mpr ⟨by linarith [u.1,v.2,w.1],by linarith [u.2,v.1,w.2]⟩

theorem binomial_sizes {m M : ℕ} (mp : 0<m) (Mp : 0<M) {s B : ℝ}
    (s0 : 0≤s) (sm : s≤m) (sM : s≤M) (f : ℕ → ℝ) (h : ∀ k,f k∈Set.Icc 0 B) :
    |binLaw m (s/m) f-binLaw M (s/M) f| ≤ B*s^2*|1/(m:ℝ)-1/(M:ℝ)| := by
  by_cases le : m≤M
  · have e := binomial_length_error mp le s0 sm f (curvature_range f h)
    rw [abs_of_nonneg (sub_nonneg.mpr ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le))))]
    linarith only [e]
  · have e := binomial_length_error Mp (le_of_not_ge le) s0 sM f (curvature_range f h)
    rw [abs_sub_comm (binLaw m _ _),abs_sub_comm (1/(m:ℝ)),abs_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (le_of_not_ge le))))]
    linarith only [e]

private theorem binLaw_one_extra (m : ℕ) (t : ℝ) (ht : t∈Set.Icc 0 1)
    (f : ℕ → ℝ) {B : ℝ} (h : ∀ k,f k∈Set.Icc 0 B) :
    |binLaw (m+1) t f-binLaw m t f|≤B*t := by
  have e := bernoulli_count_succ_mean t m f
  change binLaw (m+1) t f=(1-t)*binLaw m t f +t*binLaw m t (fun j => f (j+1)) at e
  have d := binLaw_distance (L:=m) ht (fun j => f (j+1)) f (B:=B) (fun j => abs_le.mpr
    ⟨by linarith [(h j).2,(h (j+1)).1],by linarith [(h j).1,(h (j+1)).2]⟩)
  rw [e,show (1-t)*binLaw m t f+t*binLaw m t (fun j => f (j+1))-binLaw m t f =
    t*(binLaw m t (fun j => f (j+1))-binLaw m t f) by ring,abs_mul,abs_of_nonneg ht.1,mul_comm B]
  exact mul_le_mul_of_nonneg_left d ht.1

theorem source_one_extra (m l : ℕ) (hm : m≤l+1) (hl : l≤m+1) (t : ℝ) (ht : t∈Set.Icc 0 1)
    (f : ℕ → ℝ) {B : ℝ} (h : ∀ k,f k∈Set.Icc 0 B) : |binLaw l t f-binLaw m t f|≤B*t := by
  rcases (show l=m ∨ l=m+1 ∨ m=l+1 by omega) with eq|eq|eq
  · simp [eq,mul_nonneg (le_trans (h 0).1 (h 0).2) ht.1]
  · subst l
    exact binLaw_one_extra m t ht f h
  · subst m
    rw [abs_sub_comm]
    exact binLaw_one_extra l t ht f h

/-- Reference arc for any ordinary source length M, with the physical pivot
orientation retained. Its argument s is the common expected count. -/
def lowerReference (M : ℕ) (s : ℝ) (ell : ℕ) (o : Fin (N+1)) : ℝ :=
  countProduct (fun _ => M) (fun _ => s/M) (fun v =>
    bill (N+1) g ell (arcCountFn (g:=g) ell o v))

theorem lower_reference_error (ell : ℕ) (hl : ell<g) (i : Fin n)
    (m M : ℕ) (hm : m=n/(N+1)) (mp : 0<m) (Mp : 0<M)
    (s : ℝ) (s0 : 0≤s) (sm : s≤m) (sM : s≤M) :
    |physicalArcAtThreshold N g ell i (s/m) (bill (N+1) g ell) -
        lowerReference (g:=g) M s ell (owner N i)| ≤
      (N+1:ℕ)*(N:ℝ)*(s/m+s^2*|1/(m:ℝ)-1/(M:ℝ)|) := by
  let t := s/m
  let u := s/M
  let F := fun v => bill (N+1) g ell (arcCountFn (g:=g) ell (owner N i) v)
  have tunit : t∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg s0 (by positivity),(div_le_one (by positivity)).mpr sm⟩
  have uunit : u∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg s0 (by positivity),(div_le_one (by positivity)).mpr sM⟩
  have sizes (j : Fin (N+1)) : m≤exponent N i j+1 ∧ exponent N i j≤m+1 := by
    subst m
    unfold exponent sourceTrialLength
    split <;> split <;> omega
  let delta := (N:ℝ)*(s/m+s^2*|1/(m:ℝ)-1/(M:ℝ)|)
  have each (j : Fin (N+1)) (f : ℕ → ℝ) (h : ∀ k,f k∈Set.Icc 0 (N:ℝ)) :
      |binLaw (exponent N i j) t f-binLaw M u f|≤delta := by
    have e := abs_add_le (binLaw (exponent N i j) t f-binLaw m t f) (binLaw m t f-binLaw M u f)
    rw [sub_add_sub_cancel] at e
    have a := source_one_extra m _ (sizes j).1 (sizes j).2 t tunit f h
    have b := binomial_sizes mp Mp s0 sm sM f h
    change |binLaw m t f - binLaw M u f|≤_ at b
    convert e.trans (add_le_add a b) using 1
    dsimp [delta,t]
    ring
  rw [actual_arc_count_product]
  have d := countProduct_distance (exponent N i) (fun _ => M) (fun _ => t) (fun _ => u)
    (fun _ => tunit) (fun _ => uunit) (fun _ => delta) each F (arcBill_range ell hl (owner N i))
  simpa [lowerReference,F,t,u,delta,mul_assoc] using d

end Shellsort.JK.Spectrum
end