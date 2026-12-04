import PhysicalLowProduct
noncomputable section
namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode Shellsort.JK.Certified
open scoped BigOperators
variable {n N g : ℕ} [NeZero g]

private theorem bin_character (m : ℕ) (t : ℝ) (origin step k : ZMod g) :
    ∑ z : Fin m → Bool, (bernoulliVectorWeight t m z:ℂ) *
      stdAddChar ((origin + step*(bitCount z:ZMod g))*k) =
      stdAddChar (origin*k)*(1-(t:ℂ)+(t:ℂ)*stdAddChar (step*k))^m := by
  let point (b : Bool) : ZMod g := if b then step*k else 0
  let part (b : Bool) : ℂ := (bernoulliWeight t b:ℂ)*stdAddChar (point b)
  have char (z : Fin m → Bool) : stdAddChar ((origin+step*(bitCount z:ZMod g))*k) =
      stdAddChar (origin*k)*∏ j, stdAddChar (point (z j)) := by
    rw [character_product]
    rw [←AddChar.map_add_eq_mul]
    congr 1
    unfold bitCount
    push_cast
    rw [add_mul,mul_sum,sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    cases h : z j <;> simp [point]
  have row : (∑ b : Bool, part b)=1-(t:ℂ)+(t:ℂ)*stdAddChar (step*k) := by
    simp [part,point,bernoulliWeight,add_comm]
  calc
    _ = stdAddChar (origin*k)*∑ z : Fin m → Bool,∏ j,part (z j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      rw [char]
      change ((∏ j,bernoulliWeight t (z j):ℝ):ℂ)*_=_
      simp only [part,Complex.ofReal_prod,prod_mul_distrib]
      ring
    _ = _ := by rw [←Fintype.prod_sum (fun _ : Fin m => part),row]; simp

def arcCountFn (ell : ℕ) (o : Fin (N+1)) (z : Fin (N+1) → ℕ) : ℕ :=
  bitCount (fun i : Fin N =>
    physicalMask (g:=g) (N+1) ell
      ((((o.succAbove i).val:ZMod g) + ((N+1:ℕ):ZMod g)*z (o.succAbove i)) -
       ((o.val:ZMod g)+((N+1:ℕ):ZMod g)*z o)))

/-- Physical owner deletion and all source remainders survive in a product of
ordinary binomial counts, suitable for replacing each real source length. -/
theorem actual_arc_count_product (ell : ℕ) (i : Fin n) (t : ℝ) (f : ℕ → ℝ) :
    physicalArcAtThreshold N g ell i t f =
      countProduct (exponent N i) (fun _ => t) (fun v => f (arcCountFn (g:=g) ell (owner N i) v)) := by
  let h := N+1
  let o := owner N i
  let L := exponent N i
  let F := markedPayoff o (physicalMask (g:=g) h ell) (fun j => (f j:ℂ))
  let phase (s : Fin h) (v : Fin (L s) → Bool) : ZMod g :=
    (s.val:ZMod g)+(h:ZMod g)*(bitCount v:ZMod g)
  let w (s : Fin h) (v : Fin (L s) → Bool) : ℂ := bernoulliVectorWeight t (L s) v
  have eq := product_law_fourier w phase F
  have factor (s : Fin h) (k : Fin h → ZMod g) : (∑ v,w s v*stdAddChar (phase s v*k s)) =
      stdAddChar ((s.val:ZMod g)*k s)*(1-(t:ℂ)+(t:ℂ)*stdAddChar ((h:ZMod g)*k s))^(L s) :=
    bin_character (L s) t _ _ _
  simp_rw [factor] at eq
  have actual := physicalArcAtThreshold_exact_series (N:=N) (g:=g) ell i t f
  change (physicalArcAtThreshold N g ell i t f:ℂ)=∑ k, productCoeff k F *
      ∏ s,stdAddChar ((s.val:ZMod g)*k s)*(1-(t:ℂ)+(t:ℂ)*stdAddChar ((h:ZMod g)*k s))^(L s) at actual
  apply Complex.ofReal_injective
  rw [actual,←eq]
  unfold countProduct mean productWeight
  push_cast
  rfl

omit [NeZero g] in
theorem arcCountFn_le (ell : ℕ) (o : Fin (N+1)) (v : Fin (N+1) → ℕ) :
    arcCountFn (g:=g) ell o v≤N := by
  unfold arcCountFn bitCount
  calc
    _ ≤ ∑ _j : Fin N, 1 := by apply sum_le_sum; intro j _; split <;> omega
    _ = N := by simp

theorem arcBill_range (ell : ℕ) (hl : ell<g) (o : Fin (N+1)) (v : Fin (N+1) → ℕ) :
    bill (N+1) g ell (arcCountFn (g:=g) ell o v) ∈ Set.Icc (0:ℝ) N := by
  let c := arcCountFn (g:=g) ell o v
  have kn : (N+1)*ell/g<N+1 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne g))).mpr
    (Nat.mul_lt_mul_of_pos_left hl (Nat.succ_pos _))
  have k : (((N+1)*ell/g:ℕ):ℝ) ≤ N := by exact_mod_cast (show (N+1)*ell/g≤N by omega)
  have cr : (c:ℝ)≤N := by exact_mod_cast arcCountFn_le (g:=g) ell o v
  change |(c:ℝ)-(((N+1)*ell/g:ℕ):ℝ)|∈Set.Icc (0:ℝ) N
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) c],
    by linarith [Nat.cast_nonneg (α:=ℝ) ((N+1)*ell/g)]⟩⟩

end Shellsort.JK.Spectrum
end