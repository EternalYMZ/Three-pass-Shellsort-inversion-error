import PhysicalRationalBudget

namespace Shellsort.JK.Spectrum
open Finset

def iCombine (A B : ℤ) (xs : List ℤ) : List ℤ :=
  List.zipWith (fun x y => A*x+B*y) xs xs.tail

def iTriangle (A B : ℤ) : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | m+1, xs => iTriangle A B m (iCombine A B xs)

private def scaled (s : ℚ) (v : ℤ) : ℚ := v/s

private theorem combine_scaled (A B : ℤ) (q s : ℚ) (xs : List ℤ) :
    combine (A/q) (B/q) (xs.map (scaled s)) = (iCombine A B xs).map (scaled (s*q)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change _ :: combine (A/q) (B/q) ((y::ys).map (scaled s)) = _ :: _
      rw [ih]
      congr 1
      simp only [scaled,Int.cast_add,Int.cast_mul,div_eq_mul_inv,mul_inv_rev]
      ring

private theorem triangle_scaled (A B : ℤ) (q s : ℚ) (m : ℕ) (xs : List ℤ) :
    triangle (A/q) (B/q) m (xs.map (scaled s)) = (iTriangle A B m xs).map (scaled (s*q^m)) := by
  induction m generalizing xs s with
  | zero => simp [triangle,iTriangle]
  | succ m ih =>
    rw [triangle,combine_scaled,ih,iTriangle,pow_succ']
    congr 2
    ring

private theorem scaled_samples (f : ℕ → ℤ) (n j : ℕ) (s : ℚ) :
    (samples f n j).map (scaled s)=samples (fun i => scaled s (f i)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [samples,List.map_cons,ih]

private theorem scaled_headD (xs : List ℤ) (s : ℚ) :
    (xs.map (scaled s)).headD 0 = scaled s (xs.headD 0) := by cases xs <;> simp [scaled]

def iWidth (N g ell d : ℕ) : ℤ :=
  let f := fun j : ℕ => |(j:ℤ)-(((N+1)*ell/g:ℕ):ℤ)|
  let ds := iTriangle (-1) 1 d (samples f (N-d+1+d) 0)
  |(iTriangle (g-ell) ell (N-d) ds).headD 0|

theorem iWidth_exact (N g ell d : ℕ) (gp : 0<g) :
    qWidth N g ell d=(iWidth N g ell d:ℚ)/g^(N-d) := by
  let f := fun j : ℕ => |(j:ℤ)-(((N+1)*ell/g:ℕ):ℤ)|
  let xs := samples f (N-d+1+d) 0
  let ds := iTriangle (-1) 1 d xs
  have s1 := triangle_scaled (-1) 1 1 1 d xs
  have s2 := triangle_scaled ((g:ℤ)-ell) ell (g:ℚ) 1 (N-d) ds
  simp only [Int.cast_neg,Int.cast_one,div_one,one_pow,mul_one] at s1
  simp only [Int.cast_sub,Int.cast_natCast,one_mul] at s2
  have den : (g:ℚ)≠0 := by positivity
  have cmp : ((g:ℚ)-ell)/g=1-(ell:ℚ)/g := by field_simp
  rw [cmp] at s2
  have fr : (fun i => scaled 1 (f i))=fun j : ℕ => |(j:ℚ)-(((N+1)*ell/g:ℕ):ℚ)| := by
    funext j
    simp only [f,scaled,div_one,Int.cast_abs,Int.cast_sub,Int.cast_natCast]
  have tr : xs.map (scaled 1) = samples (fun j : ℕ => |(j:ℚ)-(((N+1)*ell/g:ℕ):ℚ)|) (N-d+1+d) 0 := by
    dsimp [xs]
    rw [scaled_samples,fr]
  unfold qWidth iWidth
  dsimp only
  rw [← tr,s1]
  change |(triangle (1-(ell:ℚ)/g) ((ell:ℚ)/g) (N-d) (ds.map (scaled 1))).headD 0|=_
  rw [s2,scaled_headD,scaled,abs_div,abs_of_nonneg (by positivity : 0≤(g:ℚ)^(N-d)),←Int.cast_abs]

def terminalInt (N g ell d : ℕ) : ℤ :=
  if d=0 then 0 else (if d=1 then 1 else 125)*iWidth N g ell d*(g:ℤ)^(N-(N-d))

def iBudget (N g ell : ℕ) : ℤ :=
  (iTriangle (1000*g) (17*min (ell:ℤ) ((g:ℤ)-ell)) N
    (samples (terminalInt N g ell) (1+N) 0)).headD 0

def iDen (N g : ℕ) : ℤ := 125*(g:ℤ)^N*(1000*(g:ℤ))^N

private theorem scalar_terminal (N g ell d : ℕ) (gp : 0<g) :
    scaled (125*(g:ℚ)^N) (terminalInt N g ell d) =
      if d=0 then 0 else (if d=1 then (1/125:ℚ) else 1)*qWidth N g ell d := by
  by_cases zd : d=0
  · simp [scaled,terminalInt,zd]
  simp only [scaled,terminalInt,zd,ite_false,iWidth_exact _ _ _ _ gp]
  have pow : (g:ℚ)^(N-d)*(g:ℚ)^(N-(N-d))=(g:ℚ)^N := by rw [←pow_add]; congr 1; omega
  rw [← pow]
  by_cases one : d=1 <;> simp only [one,ite_true,ite_false,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_one, Int.cast_ofNat] <;> field_simp

theorem iBudget_exact (N g ell : ℕ) (gp : 0<g) :
    qBudget N g ell=(iBudget N g ell:ℚ)/(iDen N g:ℚ) := by
  let D : ℤ := 1000*g
  let A : ℤ := 17*min (ell:ℤ) ((g:ℤ)-ell)
  let p := (ell:ℚ)/g
  let H := min p (1-p)*(17/1000)
  have den : (D:ℚ) ≠ 0 := by dsimp [D]; norm_cast; positivity
  have gpq : 0<(g:ℚ) := by exact_mod_cast gp
  have hA : (A:ℚ)/D=H := by
    have fr : 1-p=((g:ℚ)-ell)/g := by dsimp [p]; field_simp
    dsimp only [H]
    rw [fr,min_div_div_right gpq.le]
    simp only [A,D,Int.cast_mul,Int.cast_ofNat,Int.cast_min,Int.cast_sub,Int.cast_natCast]
    ring
  let xs := samples (terminalInt N g ell) (1+N) 0
  have tri := triangle_scaled D A (D:ℚ) (125*(g:ℚ)^N) N xs
  rw [div_self den,hA] at tri
  have term : xs.map (scaled (125*(g:ℚ)^N)) =
      samples (fun d => if d=0 then 0 else (if d=1 then (1/125:ℚ) else 1)*qWidth N g ell d) (1+N) 0 := by
    dsimp only [xs]
    rw [scaled_samples]
    simp only [scalar_terminal N g ell _ gp]
  rw [term] at tri
  change (triangle 1 H N _).headD 0=_
  rw [tri,scaled_headD]
  simp only [iBudget,iDen,scaled,D,A,xs,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]

def iTotal (N g : ℕ) : ℤ := ∑ ell ∈ (range g).erase 0, iBudget N g ell

theorem iTotal_exact (N g : ℕ) (gp : 0<g) :
    qUniform N g=(iTotal N g:ℚ)/((iDen N g:ℚ)*g) := by
  unfold qUniform iTotal
  push_cast
  simp_rw [iBudget_exact _ _ _ gp]
  rw [←Finset.sum_div,div_div]

end Shellsort.JK.Spectrum