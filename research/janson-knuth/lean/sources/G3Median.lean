import Mathlib

namespace Shellsort.JK.G3

open scoped BigOperators

/-- Mass proportional to Bin(n,1/3), common normalizer (3/2)^n. -/
noncomputable def binWeight (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^j

private theorem weight_nonneg (n j : ℕ) : 0 ≤ binWeight n j := by
  unfold binWeight
  positivity

private theorem weight_pos {n j : ℕ} (hj : j ≤ n) : 0 < binWeight n j := by
  unfold binWeight
  exact div_pos (by exact_mod_cast Nat.choose_pos hj) (by positivity)

theorem weight_step {n j : ℕ} (hj : j ≤ n) :
    2*((j:ℝ)+1)*binWeight n (j+1) = ((n:ℝ)-j)*binWeight n j := by
  have id : ((n.choose (j+1):ℕ):ℝ) * ((j:ℝ)+1) =
      (n.choose j : ℝ)*((n:ℝ)-j) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold binWeight
  rw [pow_succ]
  calc
    _ = (((n.choose (j+1):ℕ):ℝ)*((j:ℝ)+1))/2^j := by ring
    _ = _ := by rw [id]; ring

/-- Pair j steps out from the two central modes of Bin(3k-1,1/3). -/
theorem reflected_weight (j d : ℕ) :
    binWeight (3*d+3*j+2) d ≤ binWeight (3*d+3*j+2) (d+2*j+1) := by
  induction j generalizing d with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    have step := weight_step (n := 3*d+2) (j := d) (by omega)
    push_cast at step
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2*((d:ℝ)+1) by positivity)).mp
    linarith
  | succ j ih =>
    let n := 3*d+3*j+5
    let q := d+2*j+2
    have inner : binWeight n (d+1) ≤ binWeight n q := by
      simpa [n,q,show 3*(d+1)+3*j+2=3*d+3*j+5 by omega,
        show d+1+2*j+1=d+2*j+2 by omega] using ih (d+1)
    have lo := weight_step (n := n) (j := d) (by dsimp [n]; omega)
    have hi := weight_step (n := n) (j := q) (by dsimp [n,q]; omega)
    have nr : (n:ℝ) = 3*d+3*j+5 := by dsimp [n]; push_cast; rfl
    have qr : (q:ℝ) = d+2*j+2 := by dsimp [q]; push_cast; rfl
    have nq : 0 ≤ (n:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast (show q ≤ n by dsimp [n,q]; omega))
    have scaled := mul_le_mul_of_nonneg_left inner
      (mul_nonneg (show (0:ℝ)≤2*((d:ℝ)+1) by positivity) nq)
    have arithmetic : 4*((d:ℝ)+1)*((q:ℝ)+1) ≤ ((n:ℝ)-d)*((n:ℝ)-q) := by
      rw [nr,qr]
      nlinarith [sq_nonneg ((j:ℝ)+1)]
    have gain := mul_le_mul_of_nonneg_right arithmetic (weight_nonneg n d)
    have low_scaled := congrArg (fun v : ℝ => ((n:ℝ)-q)*v) lo
    have high_scaled := congrArg (fun v : ℝ => (2*((d:ℝ)+1))*v) hi
    have result : binWeight n d ≤ binWeight n (q+1) := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ)<4*((d:ℝ)+1)*((q:ℝ)+1) by positivity)).mp
      nlinarith only [gain,scaled,low_scaled,high_scaled]
    simpa [n,q,show 3*d+3*(j+1)+2=3*d+3*j+5 by omega,
      show d+2*(j+1)+1=d+2*j+2+1 by omega] using result

theorem strict_weight_tail {k : ℕ} (hk : 1 ≤ k) :
    2*(∑ j ∈ Finset.range k, binWeight (3*k-1) j) <
      ∑ j ∈ Finset.range (3*k), binWeight (3*k-1) j := by
  let n := 3*k-1
  have paired :
      (∑ j ∈ Finset.range k, binWeight n j) ≤ ∑ j ∈ Finset.range k, binWeight n (k+j) := calc
    _ = ∑ j ∈ Finset.range k, binWeight n (k-1-j) :=
      (Finset.sum_range_reflect (binWeight n) k).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have jk := Finset.mem_range.mp hj
      simpa only [show 3*(k-1-j)+3*j+2=n by dsimp [n]; omega,
        show k-1-j+2*j+1=k+j by omega] using reflected_weight j (k-1-j)
  have leftover : 0 < ∑ j ∈ Finset.range k, binWeight n (k+k+j) := by
    apply Finset.sum_pos' (fun j _ => weight_nonneg n (k+k+j))
    exact ⟨0, Finset.mem_range.mpr (by omega), weight_pos (by dsimp [n]; omega)⟩
  have full := Finset.sum_range_add (binWeight n) (k+k) k
  rw [Finset.sum_range_add (binWeight n) k k] at full
  change 2*(∑ j ∈ Finset.range k, binWeight n j) < ∑ j ∈ Finset.range (3*k), binWeight n j
  rw [show 3*k=k+k+k by omega, full]
  linarith

theorem total_weight (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), binWeight n j) = (3/2:ℝ)^n := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), (1/2:ℝ)^j*1^(n-j)*(n.choose j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [binWeight,div_eq_mul_inv,mul_comm]
    _ = ((1/2:ℝ)+1)^n := (add_pow _ _ n).symm
    _ = _ := by norm_num

/-- The exact strict-left-tail statement in the normalized Bin(3k−1,1/3) weights. -/
theorem strict_median {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, binWeight (3*k-1) j)/(3/2:ℝ)^(3*k-1) < 1/2 := by
  have tail := strict_weight_tail hk
  have total := total_weight (3*k-1)
  rw [show 3*k-1+1=3*k by omega] at total
  rw [total] at tail
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

noncomputable def mass (n i : ℕ) : ℝ := binWeight n i / (3/2:ℝ)^n

noncomputable def lowerTail (n k : ℕ) : ℝ := ∑ i ∈ Finset.range k, mass n i

theorem strict_median_mass {k : ℕ} (hk : 1 ≤ k) : lowerTail (3*k-1) k < 1/2 := by
  simpa [lowerTail,mass,Finset.sum_div] using strict_median hk

private theorem mass_zero_step (n : ℕ) : mass (n+1) 0 = (2/3)*mass n 0 := by
  simp [mass,binWeight,pow_succ,div_eq_mul_inv]

private theorem mass_pascal (n i : ℕ) :
    mass (n+1) (i+1) = (2/3)*mass n (i+1) + (1/3)*mass n i := by
  simp [mass,binWeight,pow_succ,Nat.choose_succ_succ',div_eq_mul_inv]
  ring

private theorem tail_add (n k : ℕ) : lowerTail n (k+1) = lowerTail n k + mass n k := by
  simp [lowerTail,Finset.sum_range_succ]

theorem tail_next_trial (n k : ℕ) : lowerTail (n+1) (k+1) = lowerTail n (k+1)-mass n k/3 := by
  induction k with
  | zero => simp [lowerTail,mass_zero_step]; ring
  | succ k ih =>
    rw [tail_add (n+1) (k+1),tail_add n (k+1),ih,mass_pascal]
    ring

/-- At the mode of Bin(3k−3,1/3), a further trial does not increase its mass. -/
private theorem mode_mass_next {k : ℕ} (hk : 1 ≤ k) : mass (3*k-3+1) (k-1) ≤ mass (3*k-3) (k-1) := by
  cases k with
  | zero => omega
  | succ d =>
    rw [show 3*(d+1)-3=3*d by omega, Nat.add_one_sub_one]
    cases d with
    | zero => norm_num [mass,binWeight]
    | succ d =>
      let n := 3*(d+1)
      have adjacent := weight_step (n := n) (j := d) (by dsimp [n]; omega)
      have nr : (n:ℝ)=3*((d:ℝ)+1) := by dsimp [n]; push_cast; rfl
      rw [nr] at adjacent
      have rel : binWeight n d ≤ binWeight n (d+1) := by
        apply (mul_le_mul_iff_right₀ (show 0<(2:ℝ)*(d+1) by positivity)).mp
        nlinarith [weight_nonneg n d]
      have next : mass n d ≤ mass n (d+1) := div_le_div_of_nonneg_right rel (by positivity)
      change mass (n+1) (d+1) ≤ mass n (d+1)
      rw [mass_pascal]
      linarith

/-- Both regular owner classes have 3a+b>0 in the complete marked block. -/
theorem full_block_slopes {k : ℕ} (hk : 1 ≤ k) :
    0 < 3*(1-2*lowerTail (3*k-2) k)+2*mass (3*k-2) (k-1) ∧
    0 < 1-2*lowerTail (3*k-1) k := by
  have med := strict_median_mass hk
  have step := tail_next_trial (3*k-2) (k-1)
  rw [show 3*k-2+1=3*k-1 by omega, show k-1+1=k by omega] at step
  constructor <;> linarith

/-- Four exceptional source chains always have a/b > -2/3. -/
theorem residual_slope {k : ℕ} (hk : 1 ≤ k) :
    -(2/3:ℝ)*(2*mass (3*k-3) (k-1)) < 1-2*lowerTail (3*k-3) k := by
  let n := 3*k-3
  have h₁ := tail_next_trial n (k-1)
  have h₂ := tail_next_trial (n+1) (k-1)
  have hm := mode_mass_next hk
  change mass (n+1) (k-1) ≤ mass n (k-1) at hm
  rw [show k-1+1=k by omega] at h₁ h₂
  have md : lowerTail (n+1+1) k < 1/2 := by
    rw [show n+1+1=3*k-1 by dsimp [n]; omega]
    exact strict_median_mass hk
  change -(2/3:ℝ)*(2*mass n (k-1)) < 1-2*lowerTail n k
  linarith

end Shellsort.JK.G3

#print axioms Shellsort.JK.G3.strict_median
#print axioms Shellsort.JK.G3.full_block_slopes
#print axioms Shellsort.JK.G3.residual_slope
