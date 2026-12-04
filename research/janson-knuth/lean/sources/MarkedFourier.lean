import CountFourier
import JKSign.Physical
import Shellsort.CoprimePhase

/-! Marked-source rotation selection and physical endpoint phases. -/
noncomputable section
namespace Shellsort.JK.Mode
open Finset ZMod
open scoped BigOperators

variable {g : ℕ} [NeZero g]

theorem character_product {ι : Type*} (S : Finset ι) (v : ι → ZMod g) :
    (∏ i ∈ S, stdAddChar (v i)) = stdAddChar (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [hi, ih, AddChar.map_add_eq_mul]

/-- Common translation of all arguments has a single multiplier indexed by
the sum of the coordinate frequencies. -/
theorem productCoeff_translate {n : ℕ} (k : Fin n → ZMod g) (F : (Fin n → ZMod g) → ℂ)
    (j : ZMod g) :
    productCoeff k (fun x => F (fun i => x i-j)) =
      stdAddChar (-(j*(∑ i, k i))) * productCoeff k F := by
  let v : Fin n → ZMod g := fun _ => j
  let term (x : Fin n → ZMod g) := (∏ i, weight (k i) (x i)) * F (fun i => x i-j)
  have hshift (a b : ZMod g) :
      weight a (b+j) = stdAddChar (-(j*a)) * weight a b := by
    rw [weight, weight, show -((b+j)*a) = -(j*a) + -(b*a) by ring, AddChar.map_add_eq_mul]
    ring
  change (∑ x, term x) = _
  rw [← Equiv.sum_comp (Equiv.addRight v) term]
  simp only [term, Equiv.coe_addRight, Pi.add_apply, v, add_sub_cancel_right, hshift, prod_mul_distrib]
  rw [character_product]
  simp only [← mul_sum, sum_neg_distrib, productCoeff]
  simp only [mul_assoc, ← mul_sum]

/-- A marked source o supplies the left endpoint. Counting uses only the
other n sources in the pivot-relative hit set. -/
def markedPayoff {n : ℕ} (o : Fin (n+1)) (H : ZMod g → Bool) (f : ℕ → ℂ)
    (x : Fin (n+1) → ZMod g) : ℂ :=
  f (hitCount H (fun i => x (o.succAbove i)-x o))

/-- Global rotation annihilates every character whose total frequency is
nonzero. On total frequency zero the pivot coordinate disappears exactly. -/
theorem marked_rotation_selection {n : ℕ} (k : Fin (n+1) → ZMod g) (o : Fin (n+1))
    (H : ZMod g → Bool) (f : ℕ → ℂ) :
    productCoeff k (markedPayoff o H f) =
      if (∑ i, k i)=0 then
        productCoeff (fun i => k (o.succAbove i)) (fun x => f (hitCount H x)) else 0 := by
  let v (i : Fin n) := k (o.succAbove i)
  let F (x : Fin n → ZMod g) := f (hitCount H x)
  have split : productCoeff k (markedPayoff o H f) =
      ∑ j, weight (k o) j * productCoeff v (fun x => F (fun i => x i-j)) := by
    unfold productCoeff
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n+1) => ZMod g) o).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.insertNthEquiv_apply]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Fin.prod_univ_succAbove _ o]
    simp only [markedPayoff, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, F, v]
    ring
  rw [split]
  simp_rw [productCoeff_translate v F]
  have join (j : ZMod g) : weight (k o) j * (stdAddChar (-(j*∑ i, v i)) * productCoeff v F) =
      weight (∑ s, k s) j * productCoeff v F := by
    rw [Fin.sum_univ_succAbove k o]
    simp only [weight, v]
    rw [show -(j*(k o + ∑ i, k (o.succAbove i))) = -(j*k o)+ -(j*∑ i, k (o.succAbove i)) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [join]
  rw [← sum_mul, weight_sum]
  split <;> simp [v,F]

/-- All one-source terms vanish, regardless of which source is the marked one. -/
theorem marked_single_source_zero {n : ℕ} (o a : Fin (n+1)) (u : ZMod g) (hu : u ≠ 0)
    (H : ZMod g → Bool) (f : ℕ → ℂ) :
    productCoeff (fun i => if i=a then u else 0) (markedPayoff o H f) = 0 := by
  rw [marked_rotation_selection]
  simp [hu]

/-- Full product coefficient of a genuinely pivot-relative arc payoff.
Among the n nonpivot coordinates, d nontrivial frequencies give d finite
differences and n-d uniform-hit Bernoulli trials. -/
theorem marked_count_fourier {n : ℕ} (k : Fin (n+1) → ZMod g) (o : Fin (n+1))
    (H : ZMod g → Bool) (f : ℕ → ℂ) :
    let v := fun i => k (o.succAbove i)
    let d := activeCount v
    productCoeff k (markedPayoff o H f) =
      if (∑ i, k i)=0 then
        (∏ i, if v i=0 then 1 else hitMode H (v i)) *
          (((countTrial (hitMode H 0))^[n-d]) ((difference^[d]) f)) 0
      else 0 := by
  dsimp only
  rw [marked_rotation_selection, count_product_fourier]

/-- The physical arc on the label cycle consists of ell successive increments
of h, beginning one increment beyond the marked endpoint. -/
def physicalMask (h ell : ℕ) (x : ZMod g) : Bool :=
  decide (x ∈ (range ell).image (fun a => ((h*(a+1) : ℕ) : ZMod g)))

omit [NeZero g] in
theorem pivotArcHit_eq_physicalMask (h o ell y s u : ℕ) (hs : s ≠ o) :
    pivotArcHit h g o ell y s u =
      physicalMask h ell (((s+h*u : ℕ) : ZMod g)-((o+h*y : ℕ) : ZMod g)) := by
  have hm : (s+h*u)%g ∈ pivotArcSites h g o ell y ↔
      (((s+h*u : ℕ) : ZMod g)-((o+h*y : ℕ) : ZMod g)) ∈
        (range ell).image (fun a => ((h*(a+1) : ℕ) : ZMod g)) := by
    simp only [pivotArcSites, mem_image]
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨a,ha,?_⟩
      have hz := (ZMod.natCast_eq_natCast_iff' (o+h*y+h*(a+1)) (s+h*u) g).2 he
      rw [Nat.cast_add] at hz
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hz)
    · rintro ⟨a,ha,he⟩
      refine ⟨a,ha,(ZMod.natCast_eq_natCast_iff' _ _ g).1 ?_⟩
      rw [Nat.cast_add]
      exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp he)
  simp [pivotArcHit, hs, physicalMask, hm]

/-- In coprime physical labels, the zero-mode hit mass is exactly ell/g. -/
theorem physicalMask_zero_mode (h ell : ℕ) (hc : Nat.Coprime h g) (hl : ell ≤ g) :
    hitMode (physicalMask (g := g) h ell) 0 = (ell : ℂ) / (g : ℂ) := by
  let A := (range ell).image (fun a => ((h*(a+1) : ℕ) : ZMod g))
  have cardA : A.card = ell := by
    calc
      _ = (range ell).card := by
        apply card_image_of_injOn
        intro a ha b hb he
        have harr := (ZMod.natCast_eq_natCast_iff' (h*(a+1)) (h*(b+1)) g).1 he
        have hf : (h+h*a)%g = (h+h*b)%g := by
          simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using harr
        have hr := (coprime_affine_mod_eq_iff h g h a b hc).1 hf
        simpa only [Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hl),
          Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le hl)] using hr
      _ = _ := card_range ell
  change (∑ x, if decide (x ∈ A) then weight 0 x else 0) = _
  simp only [decide_eq_true_eq, weight, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  rw [← sum_filter]
  have hs : univ.filter (fun x : ZMod g => x ∈ A) = A := by ext; simp
  rw [hs, sum_const, cardA, nsmul_eq_mul, div_eq_mul_inv]

end Shellsort.JK.Mode
end

