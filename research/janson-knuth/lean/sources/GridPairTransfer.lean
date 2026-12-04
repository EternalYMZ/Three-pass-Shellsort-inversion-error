import RegularSeam

noncomputable section
namespace Shellsort.JK
open Finset Real
open scoped BigOperators

/-- Two distinct coordinates in a finite independent product retain their
original joint law for every test of the ordered pair. -/
theorem pair_marginal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (w : α→ℝ)
    (norm : ∑ a,w a=1) (i j : ι) (ij : i≠j) (F : α→α→ℝ) :
    mean (productWeight (fun _ : ι => w)) (fun x => F (x i) (x j)) =
      mean w (fun a => mean w (F a)) := by
  classical
  let W := productWeight (fun _ : ι => w)
  let v := fun (a z : α) => if z=a then (1:ℝ) else 0
  have decomp (x : ι→α) : F (x i) (x j)=∑ a,v a (x i)*F a (x j) := by simp [v,ite_mul]
  have delta (a : α) : mean w (v a)=w a := by simp [v,mean,mul_ite]
  have factor (a : α) : mean W (fun x => v a (x i)*F a (x j)) = w a*mean w (F a) :=
    (productWeight_mean_coordinate_mul (fun _ => w) (fun _ => v a) (fun _ => F a) (fun _ => norm) i j ij).trans (by rw [delta])
  change mean W _=_
  simp_rw [decomp,prefix_mean_finset_sum,factor]
  rfl

/-- A bounded, possibly configuration-dependent relative displacement is harmless
except in a seven-slot seam band. The result is uniform in both time parameters. -/
theorem expected_forward_perturb {h g u m : ℕ} (hh : 0<h) (hu : 0<u) (last : u<h)
    (large : 6*h≤g) (t : ℝ) (ht : t∈Set.Icc 0 1) (i j : Fin h) (ij : i≠j)
    (δ : (Fin h→Fin m→Bool)→ℝ) (bound : ∀ z,|δ z|≤3/(g:ℝ)) :
    let W := productWeight (fun _ : Fin h => bernoulliVectorWeight t m)
    let a := fun z : Fin h→Fin m→Bool => (u:ℝ)/h+((bitCount (z i):ℝ)-bitCount (z j))/g
    mean W (fun z => |positiveFraction (a z+δ z)-positiveFraction (a z)|) ≤ (3+14*(h:ℝ))/g := by
  let _ : NeZero g := ⟨by omega⟩
  let w := bernoulliVectorWeight t m
  let W := productWeight (fun _ : Fin h => w)
  let a := fun z : Fin h→Fin m→Bool => (u:ℝ)/h+((bitCount (z i):ℝ)-bitCount (z j))/g
  let K := fun (z : ℝ) => if (⌊z⌋:ZMod g).val∈nearSeparation h g (h-u) then (1:ℝ) else 0
  let f := fun (v b : Fin m→Bool) => K ((bitCount v:ℝ)-bitCount b)
  have norm := bernoulliVectorWeight_sum t m
  have normW := productWeight_sum (fun _ : Fin h => w) (fun _ => norm)
  have pos := productWeight_nonneg (fun _ : Fin h => w) (fun _ => bernoulliVectorWeight_nonneg t ht m)
  have each (z : Fin h→Fin m→Bool) : |positiveFraction (a z+δ z)-positiveFraction (a z)| ≤ 3/(g:ℝ)+f (z i) (z j) := by
    apply (positiveFraction_perturb (x:=a z) (bound z)).trans
    apply add_le_add (le_refl _)
    split
    · rename_i near
      let b : ℤ := (bitCount (z i):ℤ)-bitCount (z j)
      have e : (b:ℝ)=(bitCount (z i):ℝ)-bitCount (z j) := by dsimp [b]; push_cast; rfl
      have loc := regular_seam_subset hh hu last large b
      have inS := loc (by simpa only [e,a] using near)
      rw [show f (z i) (z j)=1 by dsimp only [f,K]; rw [←e,Int.floor_intCast]; simp [inS]]
    · dsimp [f,K]; split <;> norm_num
  have exactPair := pair_marginal w norm i j ij f
  have coll := binomial_near_collision hh (show 0<h-u by omega) (show h-u<h by omega) large m t ht
  change mean w (fun x => mean w (f x))≤14*(h:ℝ)/g at coll
  change mean W _ ≤ _
  have E := phaseMean_mono W pos each
  rw [mean_add,mean_const W normW,exactPair] at E
  linarith only [E,coll,show (3+14*(h:ℝ))/g=3/g+14*(h:ℝ)/g by ring]

end Shellsort.JK
