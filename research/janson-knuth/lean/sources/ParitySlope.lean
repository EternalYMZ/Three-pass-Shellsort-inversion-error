import ParityStrict

noncomputable section
open scoped BigOperators
open Finset
namespace Shellsort.JK.Families.Parity
open Shellsort.JK.Certified.Parity

private def Lip (G : Test) : Prop := ∀ x y, G x - G y ≤ |x-y|

private theorem lip_abs : Lip (fun x => |x|) := by
  intro x y
  exact sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using abs_add_le (x-y) y)

private theorem lip_step {F : Test} (hf : Lip F) {p : ℝ} (hp : p∈Set.Icc (0:ℝ) 1) :
    Lip (step p F) := by
  intro x y
  have a:=hf (x-1) (y-1)
  have b:=hf (x+1) (y+1)
  rw [show x-1-(y-1)=x-y by ring] at a
  rw [show x+1-(y+1)=x-y by ring] at b
  dsimp [step]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr a),mul_nonneg hp.1 (sub_nonneg.mpr b)]

private theorem lip_tuple {m : ℕ} (q : Fin m→ℝ) (hq : ∀ i,q i∈Set.Icc (0:ℝ) 1) :
    Lip (tupleFull q (fun x=>|x|)) := by
  induction m with
  | zero =>
    have eq : tupleFull q (fun x=>|x|) = fun x=>|x| := by
      funext x
      simp [tupleFull,mean,productWeight,signedSum]
    rw [eq]; exact lip_abs
  | succ m ih =>
    have eq : tupleFull q (fun x=>|x|) = step (q 0) (tupleFull (fun i=>q i.succ) (fun x=>|x|)) := by
      funext x
      exact tupleFull_succ _ _ _
    rw [eq]
    exact lip_step (ih _ (fun i=>hq i.succ)) (hq 0)

private theorem parameter_difference (G : Test) (hg : Lip G) (p q x : ℝ) :
    step p G x - step q G x ≤ 2*|p-q| := by
  have a:=hg (x+1) (x-1)
  have b:=hg (x-1) (x+1)
  rw [show x+1-(x-1)=(2:ℝ) by ring,abs_of_nonneg (by norm_num)] at a
  rw [show x-1-(x+1)=(-2:ℝ) by ring,abs_of_nonpos (by norm_num)] at b
  have ab : |G (x+1)-G (x-1)|≤2 := abs_le.mpr ⟨by linarith, a⟩
  have eq : step p G x - step q G x=(p-q)*(G (x+1)-G (x-1)) := by dsimp [step]; ring
  rw [eq]
  calc _ ≤ |(p-q)*(G (x+1)-G (x-1))| := le_abs_self _
       _ = |p-q| * |G (x+1)-G (x-1)| := abs_mul _ _
       _ ≤ _ := by simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left ab (abs_nonneg (p-q))

theorem shifted_product_difference {m : ℕ} (p q : Fin m→ℝ)
    (hp : ∀ i,p i∈Set.Icc (0:ℝ) 1) (hq : ∀ i,q i∈Set.Icc (0:ℝ) 1) (x : ℝ) :
    tupleFull p (fun x=>|x|) x - tupleFull q (fun x=>|x|) x ≤ 2*∑ i,|p i-q i| := by
  induction m generalizing x with
  | zero => simp [tupleFull,mean,productWeight,signedSum]
  | succ m ih =>
    let P := tupleFull (fun i=>p i.succ) (fun x=>|x|)
    let Q := tupleFull (fun i=>q i.succ) (fun x=>|x|)
    let s := 2*∑ j : Fin m, |p j.succ-q j.succ|
    have l (v : ℝ) : P v-Q v≤s := ih _ _ (fun j=>hp j.succ) (fun j=>hq j.succ) v
    have z:=parameter_difference Q (lip_tuple _ (fun j=>hq j.succ)) (p 0) (q 0) x
    have lo:0≤p 0:=(hp 0).1
    have hi:p 0≤1:=(hp 0).2
    have b : step (p 0) P x - step (p 0) Q x ≤ s := by
      dsimp [step]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (l (x-1))),
        mul_nonneg lo (sub_nonneg.mpr (l (x+1)))]
    rw [tupleFull_succ,tupleFull_succ,Fin.sum_univ_succ]
    change step (p 0) P x-step (q 0) Q x ≤ _
    dsimp [s] at b
    linarith

private theorem pow_change (L : ℕ) (x : ℝ) (hx : |x|≤1) : |x^L-1| ≤ L*|x-1| := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : x^(L+1)-1=x*(x^L-1)+(x-1) := by rw [pow_succ]; ring
    rw [e,Nat.cast_succ]
    calc _ ≤ |x*(x^L-1)|+|x-1| := abs_add_le _ _
         _ = |x| * |x^L-1|+|x-1| := by rw [abs_mul]
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg (x^L-1))]

theorem black_change (n h s : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    |black n h s t-black n h s 0| ≤ lengthAt n h s*t := by
  have hx : |1-2*t|≤1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have p := pow_change (lengthAt n h s) _ hx
  have eq : black n h s t-black n h s 0 =
      -((-1:ℝ)^s)*((1-2*t)^(lengthAt n h s)-1)/2 := by simp [black]; ring
  rw [eq,abs_div,abs_mul,abs_neg,abs_pow]
  norm_num
  rw [show 1-2*t-1= -(2*t) by ring,abs_neg,abs_of_nonneg (show 0≤2*t from by linarith [ht.1])] at p
  linarith

end Shellsort.JK.Families.Parity
end
