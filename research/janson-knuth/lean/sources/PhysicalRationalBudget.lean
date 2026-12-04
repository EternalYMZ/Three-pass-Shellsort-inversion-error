import PhysicalHeatMass
import PhysicalClockIntegral

namespace Shellsort.JK.Spectrum
open Finset ZMod Shellsort.JK.Mode
open scoped BigOperators

/-- Consecutive values beginning at j. -/
def samples {α : Type*} (f : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | n+1, j => f j :: samples f n (j+1)

def combine (A B : ℚ) (xs : List ℚ) : List ℚ :=
  List.zipWith (fun x y => A*x+B*y) xs xs.tail

def triangle (A B : ℚ) : ℕ → List ℚ → List ℚ
  | 0, xs => xs
  | m+1, xs => triangle A B m (combine A B xs)

private theorem combine_samples (A B : ℚ) (f : ℕ → ℚ) (n j : ℕ) :
    combine A B (samples f (n+1) j) = samples (fun i => A*f i + B*f (i+1)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change (_ :: combine A B (samples f (n+1) (j+1))) = (_ :: _)
    rw [ih]

private def step (A B : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ := A*f i + B*f (i+1)

private theorem map_samples {α β : Type*} (u : α → β) (f : ℕ → α) (n j : ℕ) :
    (samples f n j).map u=samples (fun i => u (f i)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [samples,List.map_cons,ih]

private theorem cast_headD (xs : List ℚ) : (xs.map (fun z : ℚ => (z:ℝ))).headD 0=(xs.headD 0:ℝ) := by
  cases xs <;> simp

private theorem triangle_cast (A B : ℚ) (f : ℕ → ℚ) (m n j : ℕ) :
    (triangle A B m (samples f (n+m) j)).map (fun z : ℚ => (z:ℝ)) =
      samples ((step (A:ℝ) (B:ℝ))^[m] (fun i => (f i:ℝ))) n j := by
  induction m generalizing f with
  | zero => exact map_samples _ f n j
  | succ m ih =>
    rw [triangle,show n+(m+1)=(n+m)+1 by omega,combine_samples,ih,Function.iterate_succ_apply]
    congr 2

private theorem triangle_samples (A B : ℚ) (f : ℕ → ℚ) (m n j : ℕ) :
    triangle A B m (samples f (n+m) j) =
      samples ((fun (q : ℕ → ℚ) (i : ℕ) => A*q i + B*q (i+1))^[m] f) n j := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [triangle,show n+(m+1)=(n+m)+1 by omega,combine_samples,ih,Function.iterate_succ_apply]

/-- Finite-difference width evaluated by a Pascal triangle. -/
def qWidth (N g ell d : ℕ) : ℚ :=
  let p := (ell:ℚ)/g
  let f := fun j : ℕ => |(j:ℚ)-(((N+1)*ell/g:ℕ):ℚ)|
  let delta := triangle (-1) 1 d (samples f (N-d+1+d) 0)
  |(triangle (1-p) p (N-d) delta).headD 0|

private theorem step_trials (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ((step (1-p) p)^[m] f) 0 = trialExpectation (List.replicate m p) f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,trialExpectation,Function.iterate_succ_apply]; apply ih

private theorem step_cast_iter (A B : ℚ) (m : ℕ) (f : ℕ → ℚ) :
    (fun i => (((fun (q : ℕ → ℚ) (i : ℕ) => A*q i+B*q (i+1))^[m] f) i:ℝ)) =
    (step (A:ℝ) (B:ℝ))^[m] (fun i => (f i:ℝ)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    congr 1

theorem qWidth_exact (N g ell d : ℕ) : (qWidth N g ell d:ℝ)=widthTerm N g ell d := by
  let f := fun j : ℕ => |(j:ℚ)-(((N+1)*ell/g:ℕ):ℚ)|
  let p := (ell:ℚ)/g
  let D := (fun (q : ℕ → ℚ) (i : ℕ) => (-1:ℚ)*q i+1*q (i+1))^[d] f
  have h := triangle_cast (1-p) p D (N-d) 1 0
  rw [show 1+(N-d)=N-d+1 by omega] at h
  simp only [samples] at h
  have hd := congrArg (fun xs : List ℝ => xs.headD 0) h
  rw [cast_headD] at hd
  have dd := step_cast_iter (-1) 1 d f
  have op : step (-1) 1=realDifference := by funext v i; dsimp [step,realDifference]; ring
  have pay : (fun i => (f i:ℝ))=bill (N+1) g ell := by funext i; simp [f,bill]
  change (fun i => (D i:ℝ))=_ at dd
  push_cast at dd
  rw [op,pay] at dd
  simp only [List.headD_cons,Rat.cast_sub,Rat.cast_one] at hd
  rw [dd,step_trials] at hd
  change ((|(triangle (1-p) p (N-d) (triangle (-1) 1 d (samples f (N-d+1+d) 0))).headD 0|:ℚ):ℝ)=_
  rw [triangle_samples]
  change ((|(triangle (1-p) p (N-d) (samples D (N-d+1) 0)).headD 0|:ℚ):ℝ)=_
  rw [Rat.cast_abs]
  apply congrArg abs
  simpa only [samples,p,Rat.cast_div,Rat.cast_natCast] using hd

def qBudget (N g ell : ℕ) : ℚ :=
  let p := (ell:ℚ)/g
  let H := min p (1-p)*(17/1000)
  let T := fun d => if d=0 then 0 else (if d=1 then (1/125:ℚ) else 1)*qWidth N g ell d
  (triangle 1 H N (samples T (1+N) 0)).headD 0

private theorem budget_step (w : ℕ → ℝ) (H c : ℝ) (m : ℕ) :
    (step 1 H)^[m] (fun d => if d=0 then 0 else (if d=1 then c else 1)*w d)=budgetRec w H c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih]
    funext d
    simp [step,budgetRec]

theorem qBudget_exact (N g ell : ℕ) : (qBudget N g ell:ℝ) =
    budgetRec (widthTerm N g ell) (min ((ell:ℝ)/g) (1-(ell:ℝ)/g)*(17/1000)) (1/125) N 0 := by
  let p := (ell:ℚ)/g
  let H := min p (1-p)*(17/1000)
  let T := fun d => if d=0 then 0 else (if d=1 then (1/125:ℚ) else 1)*qWidth N g ell d
  have hh := congrArg (fun xs : List ℝ => xs.headD 0) (triangle_cast 1 H T N 1 0)
  simp only [cast_headD,samples,List.headD_cons,Rat.cast_one] at hh
  have tt : (fun d => (T d:ℝ))=fun d => if d=0 then 0 else (if d=1 then (1/125:ℝ) else 1)*widthTerm N g ell d := by
    funext d
    by_cases e : d=0 <;> by_cases v : d=1 <;> simp [T,e,v,qWidth_exact]
  rw [tt,budget_step] at hh
  simpa [qBudget,p,H,T] using hh

def qUniform (N g : ℕ) : ℚ := (∑ ell ∈ (range g).erase 0, qBudget N g ell)/(g:ℚ)

theorem uniform_le_qUniform {N g : ℕ} [NeZero g] (hg : 25≤g) (gu : g≤131) (hc : (N+1).Coprime g) :
    uniformConstant N g ≤ (qUniform N g:ℝ) := by
  have gp : 0<(g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  rw [uniformConstant_eq_widthRec N g hc,qUniform]
  push_cast
  apply div_le_div_of_nonneg_right _ gp.le
  apply sum_le_sum
  intro ell hl
  have hl' : ell≤g := (mem_range.mp (mem_erase.mp hl).2).le
  have hr : (ell:ℝ)≤g := by exact_mod_cast hl'
  have p0 : 0≤min ((ell:ℝ)/g) (1-(ell:ℝ)/g) := le_min (by positivity) (sub_nonneg.mpr ((div_le_one gp).mpr hr))
  rw [qBudget_exact]
  exact widthRec_le_budget N ell _ _ (mul_nonneg p0 (by norm_num)) (by norm_num)
    (coordinateMass hg gu (N+1) ell hc hl') (heatPeak hg (N+1) hc) N 0 0 (by simp) (by simp)

theorem half_exp_small : Real.exp (1/2) ≤ 33/20 := by
  have e := Real.exp_one_lt_d9
  have eq : Real.exp (1/2)^2=Real.exp 1 := by rw [sq,←Real.exp_add]; norm_num
  nlinarith only [eq,e,sq_nonneg (Real.exp (1/2)-33/20),Real.exp_pos (1/2)]

open Shellsort.JK.Tail Shellsort.JK.Abel in
/-- A rational, gap-only test discharges all upper-clock values for the actual source. -/
theorem actual_strict_from_rational_budget {n N g : ℕ} [NeZero g]
    (hn : 0<n) (hc : (N+1).Coprime g) (hg : 25≤g) (gu : g≤131)
    (a : ℝ) (ha : a=physicalScale n N g) (large : 4≤a) (q : List ℤ) (len : q.length=512)
    (D : ℕ) (Dp : 0<D)
    (cells : ∀ (j : ℕ) (hj : j<q.length), ∀ t ∈ Set.Icc (knot a j) (knot a (j+1)),
      (q[j]:ℝ) ≤ D*signedProfile n (N+1) g t)
    (price : (1500*2048:ℚ)*D*((9/250)*(33/20)*qUniform N g) < (listPrice q:ℚ)) :
    Certified.actualCost n (N+1) g < (n:ℝ)*psi (N+1) g := by
  have ur := uniform_le_qUniform hg gu hc
  have hp : (1500*2048:ℝ)*D*((9/250)*(33/20)*(qUniform N g:ℝ)) < (listPrice q:ℝ) := by
    have p := Rat.cast_lt (K:=ℝ) |>.mpr price
    push_cast at p
    exact p
  apply actual_strict_from_low_cells hn hc hg a ha large q len D (by exact_mod_cast Dp) cells
  apply lt_of_le_of_lt _ hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul half_exp_small ur (uniformConstant_nonneg ..) (by norm_num)

end Shellsort.JK.Spectrum