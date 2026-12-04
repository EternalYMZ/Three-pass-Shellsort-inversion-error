import Shellsort.FiniteMoments
import Mathlib.Data.Nat.Choose.Vandermonde

/-! One-sided total variation of finite real masses and sampling without replacement. -/
namespace BernQuad
open scoped BigOperators
open Shellsort

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Excess mass of `p` over `q`. For equal total mass this is their total variation. -/
noncomputable def excess (p q : α → ℝ) : ℝ := ∑ i, max (p i - q i) 0

theorem excess_sub_swap (p q : α → ℝ) :
    excess p q - excess q p = (∑ i, p i) - ∑ i, q i := by
  simp only [excess, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i ≤ p i
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem excess_symm (p q : α → ℝ) (hm : ∑ i, p i = ∑ i, q i) :
    excess p q = excess q p := by
  linarith [excess_sub_swap p q]

theorem excess_eq_half_L1 (p q : α → ℝ) (hm : ∑ i, p i = ∑ i, q i) :
    excess p q = (∑ i, |p i - q i|) / 2 := by
  have h : excess p q + excess q p = ∑ i, |p i - q i| := by
    rw [excess, excess, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : q i ≤ p i
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
  linarith [excess_symm p q hm]

/-- The signed measures can even have different total mass in this direction. -/
theorem mean_sub_le_excess (p q f : α → ℝ) (L : ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hfL : ∀ i, f i ≤ L) :
    mean p f - mean q f ≤ L * excess p q := by
  rw [mean, mean, ← Finset.sum_sub_distrib, excess, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, mul_comm L]
  exact mul_le_mul (le_max_left _ _) (hfL i) (hf0 i) (le_max_right _ _)

theorem abs_mean_sub_le_excess (p q f : α → ℝ) (L : ℝ)
    (hm : ∑ i, p i = ∑ i, q i) (hf0 : ∀ i, 0 ≤ f i) (hfL : ∀ i, f i ≤ L) :
    |mean p f - mean q f| ≤ L * excess p q := by
  have forward := mean_sub_le_excess p q f L hf0 hfL
  have reverse := mean_sub_le_excess q p f L hf0 hfL
  rw [← excess_symm p q hm] at reverse
  exact abs_le.mpr ⟨by linarith, forward⟩

/-- The payoff taking its upper endpoint on the positive difference set attains the bound. -/
theorem mean_sub_indicator_eq_excess (p q : α → ℝ) (L : ℝ) :
    mean p (fun i => if q i ≤ p i then L else 0) -
      mean q (fun i => if q i ≤ p i then L else 0) = L * excess p q := by
  rw [mean, mean, ← Finset.sum_sub_distrib, excess, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i ≤ p i
  · rw [ite_eq_left h, max_eq_left (by linarith)]
    ring
  · simp [h, max_eq_right (by linarith : p i - q i ≤ 0)]

/-- A common transition rule on finite spaces, with source index first. -/
structure IsMarkov (K : α → β → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row_sum : ∀ i, ∑ j, K i j = 1

noncomputable def push (K : α → β → ℝ) (p : α → ℝ) (j : β) : ℝ :=
  ∑ i, p i * K i j

theorem push_total {K : α → β → ℝ} (hK : IsMarkov K) (p : α → ℝ) :
    ∑ j, push K p j = ∑ i, p i := by
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK.row_sum, mul_one]

theorem push_nonneg {K : α → β → ℝ} (hK : IsMarkov K) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (j : β) : 0 ≤ push K p j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hK.nonneg i j)

theorem excess_push_le {K : α → β → ℝ} (hK : IsMarkov K) (p q : α → ℝ) :
    excess (push K p) (push K q) ≤ excess p q := by
  calc
    excess (push K p) (push K q) ≤ ∑ j, ∑ i, max (p i - q i) 0 * K i j := by
      apply Finset.sum_le_sum
      intro j _
      apply max_le
      · rw [push, push, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hK.nonneg i j)
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hK.nonneg i j)
    _ = excess p q := push_total hK _

/-- If a shared reverse transition recovers both masses, variation is preserved. -/
theorem excess_push_eq_of_recovery {K : α → β → ℝ} {R : β → α → ℝ}
    (hK : IsMarkov K) (hR : IsMarkov R) (p q : α → ℝ)
    (hp : push R (push K p) = p) (hq : push R (push K q) = q) :
    excess (push K p) (push K q) = excess p q := by
  apply le_antisymm (excess_push_le hK p q)
  simpa only [hp, hq] using excess_push_le hR (push K p) (push K q)

/-- The probability of `j` successes among a fixed sample of `d`, conditional on `s`
successes among `N`. The two choose factors count assignments inside and outside the sample. -/
noncomputable def hypergeom (N d : ℕ) (s : Fin (N+1)) (j : Fin (d+1)) : ℝ :=
  if j.val ≤ s.val then
    ((d.choose j.val : ℝ) * (N-d).choose (s.val-j.val)) / N.choose s.val
  else 0

private theorem split_count_sum (N d s : ℕ) (hd : d ≤ N) :
    (∑ j ∈ Finset.range (d+1), if j ≤ s then d.choose j * (N-d).choose (s-j) else 0) =
      N.choose s := by
  have vand := Nat.add_choose_eq d (N-d) s
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show d+(N-d)=N by omega] at vand
  rw [vand]
  rcases le_total d s with h | h
  · calc
      _ = ∑ j ∈ Finset.range (d+1), d.choose j * (N-d).choose (s-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega : d+1 ≤ s+1))
        intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hj; omega), zero_mul]
  · calc
      _ = ∑ j ∈ Finset.range (s+1), (if j ≤ s then d.choose j * (N-d).choose (s-j) else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : s+1 ≤ d+1))
        intro j _ hj
        exact ite_eq_right (by simp only [Finset.mem_range] at hj; omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (by have := Finset.mem_range.mp hj; omega)

theorem hypergeom_markov (N d : ℕ) (hd : d ≤ N) : IsMarkov (hypergeom N d) where
  nonneg := by
    intro s j
    unfold hypergeom
    split_ifs <;> positivity
  row_sum := by
    intro s
    have hz : (N.choose s.val : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show s.val ≤ N by have := s.isLt; omega)).ne'
    have hs : (∑ j ∈ Finset.range (d+1), if j ≤ s.val then
        (d.choose j : ℝ) * (N-d).choose (s.val-j) else 0) = N.choose s.val := by
      exact_mod_cast split_count_sum N d s.val hd
    let w (j : ℕ) : ℝ :=
      if j ≤ s.val then (d.choose j : ℝ) * (N-d).choose (s.val-j) else 0
    calc
      _ = ∑ j : Fin (d+1), w j.val / N.choose s.val := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j.val ≤ s.val <;> simp [w, hypergeom, h]
      _ = (∑ j ∈ Finset.range (d+1), w j) / N.choose s.val := by
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range w]
      _ = 1 := by rw [show (∑ j ∈ Finset.range (d+1), w j) = _ from hs, div_self hz]

theorem excess_thinning_le (N d : ℕ) (hd : d ≤ N) (p q : Fin (N+1) → ℝ) :
    excess (push (hypergeom N d) p) (push (hypergeom N d) q) ≤ excess p q :=
  excess_push_le (hypergeom_markov N d hd) p q

/-- The maximizing remainders may differ between the two finite arrays. -/
theorem finite_argmax_error {ρ : Type*} (rs : Finset ρ) (hne : rs.Nonempty)
    (A B : ρ → ℝ) (e : ℝ) (h : ∀ r ∈ rs, |A r - B r| ≤ e) :
    ∃ a ∈ rs, ∃ b ∈ rs, (∀ r ∈ rs, A r ≤ A a) ∧ (∀ r ∈ rs, B r ≤ B b) ∧
      |A a - B b| ≤ e := by
  obtain ⟨a, ha, hA⟩ := rs.exists_max_image A hne
  obtain ⟨b, hb, hB⟩ := rs.exists_max_image B hne
  refine ⟨a, ha, b, hb, hA, hB, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp (h b hb)).1, hA b hb]
  · linarith [(abs_le.mp (h a ha)).2, hB a ha]

end BernQuad
