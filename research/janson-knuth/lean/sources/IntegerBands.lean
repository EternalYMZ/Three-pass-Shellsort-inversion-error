import AbelBands
import Mathlib.Data.Nat.Sqrt

/-! Directed integer square roots certify clock masses, including the zero-length endpoint. -/
noncomputable section
namespace Shellsort.JK.Abel
open Shellsort.JK.Truncation

def scaledRadicand (S k j : ℕ) : ℕ := S^2*(k-4*j)
def massRoot (S k j : ℕ) : ℕ := Nat.sqrt (scaledRadicand S k j / k)

/-- Input coordinates are k/d for the scale and j/d for the cutoff. -/
def massFloor (S k j : ℕ) : ℤ :=
  if k ≤ 4*j then S else (S:ℤ) - massRoot S k j - 1
def massCeil (S k j : ℕ) : ℤ :=
  if k ≤ 4*j then S else (S:ℤ) - massRoot S k j

theorem massRoot_squares {S k j : ℕ} (hk : 0<k) :
    (massRoot S k j)^2*k ≤ scaledRadicand S k j ∧
    scaledRadicand S k j < (massRoot S k j+1)^2*k := by
  unfold massRoot
  constructor
  · exact (Nat.le_div_iff_mul_le hk).mp (Nat.sqrt_le' _)
  · exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_sqrt' _)

theorem mass_bounds {S d k j : ℕ} (hS : 0<S) (hd : 0<d) (hj : 0<j) :
    (massFloor S k j:ℝ) ≤ S*lowMass ((k:ℝ)/d) ((j:ℝ)/d) ∧
    S*lowMass ((k:ℝ)/d) ((j:ℝ)/d) ≤ (massCeil S k j:ℝ) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have sp : 0 < (S:ℝ) := by exact_mod_cast hS
  have test : (k:ℝ)/d ≤ 4*((j:ℝ)/d) ↔ k ≤ 4*j := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right dp]
    exact_mod_cast Iff.rfl
  rw [lowMass_exact (by positivity) (by positivity)]
  by_cases inside : k ≤ 4*j
  · simp [test.mpr inside, massFloor, massCeil, inside]
  have exterior := lt_of_not_ge inside
  have kp : 0 < k := by omega
  have kr : 0 < (k:ℝ) := by exact_mod_cast kp
  obtain ⟨lo,hi⟩ := massRoot_squares (S:=S) (j:=j) kp
  let q := massRoot S k j
  have lr : (q:ℝ)^2*k ≤ (S:ℝ)^2*((k:ℝ)-4*j) := by
    have z : (q:ℝ)^2*k ≤ (scaledRadicand S k j:ℝ) := by exact_mod_cast lo
    simpa only [scaledRadicand, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub exterior.le, Nat.cast_ofNat] using z
  have ur : (S:ℝ)^2*((k:ℝ)-4*j) ≤ ((q:ℝ)+1)^2*k := by
    have z : (scaledRadicand S k j:ℝ) < ((q:ℝ)+1)^2*k := by exact_mod_cast hi
    simpa only [scaledRadicand, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub exterior.le, Nat.cast_ofNat] using z.le
  let x : ℝ := ((k:ℝ)-4*j)/k
  have ident : 1 - 4*((j:ℝ)/d)/((k:ℝ)/d) = x := by dsimp [x]; field_simp
  have x0 : 0 ≤ x := div_nonneg
    (sub_nonneg.mpr (show (4:ℝ)*j ≤ k by exact_mod_cast exterior.le)) kr.le
  have xs : x*k = (k:ℝ)-4*j := div_mul_cancel₀ _ kr.ne'
  have rs := Real.sq_sqrt x0
  have sq : ((S:ℝ)*Real.sqrt x)^2*k = (S:ℝ)^2*((k:ℝ)-4*j) := by
    rw [mul_pow,rs,mul_assoc,xs]
  rw [← sq] at lr ur
  have mpos : 0 ≤ (S:ℝ)*Real.sqrt x := by positivity
  have qpos : 0 ≤ (q:ℝ) := by positivity
  have v1 := (sq_le_sq₀ qpos mpos).mp ((mul_le_mul_iff_left₀ kr).mp lr)
  have v2 := (sq_le_sq₀ mpos (show 0 ≤ (q:ℝ)+1 by positivity)).mp
    ((mul_le_mul_iff_left₀ kr).mp ur)
  rw [ite_eq_right (fun e => inside (test.mp e)),ident]
  simp only [massFloor, massCeil, ite_eq_right inside, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  change (S:ℝ)-q-1 ≤ _ ∧ _ ≤ (S:ℝ)-q
  constructor <;> linarith

def integerTerm (S l r : ℕ) (v : ℕ × ℤ) : ℤ :=
  if 0 ≤ v.2 then v.2 * massFloor S r v.1 else v.2 * massCeil S l v.1

def integerScore (S l r : ℕ) (tail : ℤ) (xs : List (ℕ × ℤ)) : ℤ :=
  (S:ℤ)*tail + (xs.map (integerTerm S l r)).sum

/-- The input list is the list of signed jumps, with each cutoff measured in
integer ticks. This is what is evaluated by kernel reduction on concrete tables. -/
theorem integerScore_sound {S d l r : ℕ} (hS : 0<S) (hd : 0<d) (tail : ℤ)
    (xs : List (ℕ × ℤ)) (cutpos : ∀ v ∈ xs, 0<v.1) :
    (integerScore S l r tail xs : ℝ) ≤ S * ((tail:ℝ) +
      ∑ i : Fin xs.length, if 0 ≤ (xs.get i).2 then
        ((xs.get i).2:ℝ) * lowMass ((r:ℝ)/d) (((xs.get i).1:ℝ)/d) else
        ((xs.get i).2:ℝ) * lowMass ((l:ℝ)/d) (((xs.get i).1:ℝ)/d)) := by
  have sum_eq : (xs.map (integerTerm S l r)).sum =
      ∑ i : Fin xs.length, integerTerm S l r (xs.get i) := by
    rw [← List.sum_ofFn, ← Function.comp_def (f:=integerTerm S l r) (g:=xs.get),
      ← List.map_ofFn, List.ofFn_get]
  simp only [integerScore, sum_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, mul_add, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  have jp := cutpos _ (List.get_mem xs i)
  by_cases hi : 0 ≤ (xs.get i).2
  · simp only [integerTerm, ite_eq_left hi, Int.cast_mul]
    have cmp := mul_le_mul_of_nonneg_left (mass_bounds (k:=r) hS hd jp).1
      (show (0:ℝ) ≤ (xs.get i).2 by exact_mod_cast hi)
    linarith only [cmp]
  · simp only [integerTerm, ite_eq_right hi, Int.cast_mul]
    have cmp := mul_le_mul_of_nonpos_left (mass_bounds (k:=l) hS hd jp).2
      (show ((xs.get i).2:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hi))
    linarith only [cmp]

/-- A finite list of adjacent closed bands covers every integer clock tick
between its endpoints *and* every real point between those ticks. -/
def validCover (S : ℕ) (tail : ℤ) (xs : List (ℕ × ℤ)) (finish : ℕ) :
    ℕ → List ℕ → Bool
  | start, [] => decide (start = finish)
  | start, stop :: rest =>
    decide (start < stop ∧ 0 < integerScore S start stop tail xs) &&
      validCover S tail xs finish stop rest

theorem exists_scored_band {S finish start : ℕ} {tail : ℤ} {xs : List (ℕ × ℤ)}
    {ends : List ℕ} (valid : validCover S tail xs finish start ends = true)
    (nonempty : start < finish) {a : ℝ} (ha : (start:ℝ) ≤ a) (hb : a ≤ (finish:ℝ)) :
    ∃ l r : ℕ, (l:ℝ) ≤ a ∧ a ≤ (r:ℝ) ∧ 0 < integerScore S l r tail xs := by
  induction ends generalizing start with
  | nil =>
    simp [validCover] at valid
    omega
  | cons stop rest ih =>
    simp only [validCover, Bool.and_eq_true, decide_eq_true_eq] at valid
    by_cases here : a ≤ (stop:ℝ)
    · exact ⟨start,stop,ha,here,valid.1.2⟩
    have lt : stop < finish := by
      exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge here) hb)
    exact ih valid.2 lt (le_of_not_ge here)

structure GridCover where
  first : ℕ
  finish : ℕ
  tail : ℤ
  jumps : List (ℕ × ℤ)
  ends : List ℕ

def GridCover.passes (c : GridCover) (S : ℕ) : Bool :=
  decide (c.first < c.finish) && c.jumps.all (fun v => decide (0<v.1)) &&
    validCover S c.tail c.jumps c.finish c.first c.ends

theorem GridCover.integral_pos (c : GridCover) {S d : ℕ} (hS : 0<S) (hd : 0<d)
    (ok : c.passes S = true) {a : ℝ} (left : (c.first:ℝ)/d ≤ a)
    (right : a ≤ (c.finish:ℝ)/d) (F : ℝ → ℝ)
    (integrable : IntervalIntegrable F MeasureTheory.volume 0 1)
    (profile : ∀ t ∈ Set.Icc (0:ℝ) 1, stepProfile c.tail Finset.univ
      (fun i : Fin c.jumps.length => ((c.jumps.get i).1:ℝ)/d)
      (fun i => ((c.jumps.get i).2:ℝ)) a t ≤ F t) :
    0 < ∫ t in (0:ℝ)..1, F t := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have sp : (0:ℝ) < S := by exact_mod_cast hS
  simp only [GridCover.passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨l,r,hl,hr,good⟩ := exists_scored_band ok.2 ok.1.1
    ((div_le_iff₀ dp).mp left) ((le_div_iff₀ dp).mp right)
  have score := integerScore_sound (l:=l) (r:=r) hS hd c.tail c.jumps
    ok.1.2
  have actual := band_lower Finset.univ
    (fun i : Fin c.jumps.length => ((c.jumps.get i).1:ℝ)/d) (fun i => ((c.jumps.get i).2:ℝ))
    ((div_le_iff₀ dp).mpr hl) ((le_div_iff₀ dp).mpr hr) F integrable profile
  have pos : 0 < (integerScore S l r c.tail c.jumps:ℝ) := by exact_mod_cast good
  have before := pos_of_mul_pos_right (pos.trans_le score) sp.le
  apply lt_of_lt_of_le _ actual
  simpa only [Int.cast_nonneg_iff] using before

def GridCover.joins (finish : ℕ) : ℕ → List GridCover → Bool
  | start, [] => decide (start = finish)
  | start, c :: rest =>
    decide (c.first = start ∧ start < c.finish) && GridCover.joins finish c.finish rest

theorem GridCover.find {start finish : ℕ} {xs : List GridCover}
    (ok : GridCover.joins finish start xs = true) (nonempty : start < finish)
    {a : ℝ} (ha : (start:ℝ) ≤ a) (hb : a ≤ (finish:ℝ)) :
    ∃ c ∈ xs, (c.first:ℝ) ≤ a ∧ a ≤ (c.finish:ℝ) := by
  induction xs generalizing start with
  | nil =>
    simp [GridCover.joins] at ok
    omega
  | cons c rest ih =>
    simp only [GridCover.joins, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases here : a ≤ (c.finish:ℝ)
    · exact ⟨c, List.mem_cons_self, ok.1.1 ▸ ha, here⟩
    have lt : c.finish < finish := by
      exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge here) hb)
    obtain ⟨b,bm,bl,br⟩ := ih ok.2 lt (le_of_not_ge here)
    exact ⟨b,List.mem_cons_of_mem _ bm,bl,br⟩

end Shellsort.JK.Abel
end
