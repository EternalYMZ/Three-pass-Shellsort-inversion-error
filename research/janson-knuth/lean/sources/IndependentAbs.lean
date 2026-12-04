import Shellsort.ProductTransport
import Shellsort.F09SecondSources

noncomputable section
namespace Shellsort.F09.Stein
open Finset
open scoped BigOperators

private theorem const_mul_mean {α : Type*} [Fintype α] (w F : α → ℝ) (c : ℝ) :
    mean w (fun a => c*F a) = c*mean w F := by
  simp only [mean, Finset.mul_sum]; apply sum_congr rfl; intro a _; ring

private theorem mean_dist {α : Type*} [Fintype α] (w F G B : α → ℝ)
    (nw : ∀ x, 0≤w x) (e : ∀ x, |F x-G x|≤B x) :
    |mean w F-mean w G| ≤ mean w B := by
  rw [← mean_sub]
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (nw x)]
  exact mul_le_mul_of_nonneg_left (e x) (nw x)

/-- Factor an observable of one independent summand against an arbitrary
function of the sum with that coordinate left out. -/
private theorem factor {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (wn : ∀ i, ∑ a, w i a = 1) (i : ι)
    (f : β i → ℝ) (J : ℝ → ℝ) :
    mean (productWeight w) (fun x => f (x i)*J (∑ j ∈ univ.erase i, X j (x j))) =
      mean (w i) f * mean (productWeight w) (fun x => J (∑ j ∈ univ.erase i, X j (x j))) := by
  let F (a : β i) (x : ∀ j, β j) := f a*J (∑ j ∈ univ.erase i, X j (x j))
  have ignore (a : β i) (x z : ∀ j, β j) (eq : ∀ j, j≠i → x j=z j) : F a x=F a z := by
    have h := Finset.sum_congr (s₁:=univ.erase i) rfl (fun j hj =>
      congrArg (X j) (eq j (mem_erase.mp hj).1))
    dsimp [F]; rw [h]
  rw [productWeight_owner_diagonal w i (wn i) F ignore]
  simp only [F, const_mul_mean]
  unfold mean
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  ring

private theorem moment_product {α : Type*} [Fintype α] (w X : α → ℝ)
    (nw : ∀ x, 0≤w x) (wn : ∑ x,w x=1) :
    (mean w (fun a => X a^2))*mean w (fun a => |X a|) ≤ mean w (fun a => |X a|^3) := by
  let A a := |X a|
  have atPair (x y : α) : 3*(X x)^2*A y ≤ 2*(A x)^3+(A y)^3 := by
    have h : 0≤(A x-A y)^2*(2*A x+A y) := mul_nonneg (sq_nonneg _) (by dsimp [A]; positivity)
    have sq : A x^2=X x^2 := sq_abs _
    nlinarith only [h, congrArg (fun z : ℝ => z*A y) sq]
  have inner (x : α) := Shellsort.F09Second.mean_mono' nw (atPair x)
  simp_rw [const_mul_mean, mean_add, mean_const w wn] at inner
  have outer := Shellsort.F09Second.mean_mono' nw inner
  have E : mean w (fun x => 3*(X x)^2*mean w A) = 3*(mean w (fun x => X x^2))*mean w A := by
    generalize mean w A = v
    simp only [mean, Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl; intro _ _; ring
  rw [E, mean_add, const_mul_mean, mean_const w wn] at outer
  dsimp [A] at outer
  linarith

/-- An elementary Stein bound for the absolute moment. X consists of independent
centered finite variables whose variances sum to one. Only the scalar test-function
estimates enter here; the normal absolute-value solution supplies them separately. -/
theorem normalized_abs_error {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (w X : ∀ i, β i → ℝ) (nw : ∀ i a, 0≤w i a) (wn : ∀ i, ∑ a, w i a=1)
    (center : ∀ i, mean (w i) (X i)=0) (unit : (∑ i, mean (w i) (fun a => X i a ^ 2))=1)
    (f df : ℝ → ℝ) (c L : ℝ) (nnL : 0≤L)
    (stein : ∀ s, df s-s*f s=|s|-c)
    (lip : ∀ x y, |df x-df y|≤L*|x-y|)
    (taylor : ∀ t a, |f (t+a)-f t-a*df t|≤L*a^2) :
    |mean (productWeight w) (fun x => |∑ i, X i (x i)|)-c| ≤
      (2*L)*∑ i, mean (w i) (fun a => |X i a|^3) := by
  let W := productWeight w
  let S (x : ∀ i, β i) := ∑ i, X i (x i)
  let T (i : ι) (x : ∀ i, β i) := ∑ j ∈ univ.erase i, X j (x j)
  let V i := mean (w i) (fun a => (X i a)^2)
  let M i := mean (w i) (fun a => |X i a|^3)
  have split i x : S x=T i x+X i (x i) := (sum_erase_add _ _ (mem_univ i)).symm
  have non := productWeight_nonneg w nw
  have unitW := productWeight_sum w wn
  have one i : |V i * mean W (fun x => df (S x)) - mean W (fun x => X i (x i)*f (S x))| ≤ 2*L*M i := by
    let R := mean W (fun x => df (T i x))
    let U := mean W (fun x => X i (x i)*f (S x))
    have vnon : 0≤V i := Finset.sum_nonneg fun j _ => mul_nonneg (nw i j) (sq_nonneg _)
    have compare := mean_dist W (fun x => df (S x)) (fun x => df (T i x)) (fun x => L*|X i (x i)|)
      non (fun x => by simpa only [split i x, add_sub_cancel_left] using lip (S x) (T i x))
    rw [const_mul_mean, productWeight_mean_coordinate w (fun j a => |X j a|) wn i] at compare
    have moment := moment_product (w i) (X i) (nw i) (wn i)
    have e₁ : |V i * mean W (fun x => df (S x)) - V i*R| ≤ L*M i := by
      rw [← mul_sub, abs_mul, abs_of_nonneg vnon]
      dsimp [R]
      have a := mul_le_mul_of_nonneg_left compare vnon
      have b := mul_le_mul_of_nonneg_left moment nnL
      dsimp [V,M] at *
      linarith only [a,b]
    have tzero := factor w X wn i (X i) f
    rw [center,zero_mul] at tzero
    have tsecond := factor w X wn i (fun a => X i a ^ 2) df
    have e₂ := mean_dist W (fun x => X i (x i)*f (S x))
      (fun x => X i (x i)*f (T i x) + X i (x i)^2*df (T i x))
      (fun x => L*|X i (x i)|^3) non (fun x => by
        have e := mul_le_mul_of_nonneg_left (taylor (T i x) (X i (x i))) (abs_nonneg (X i (x i)))
        rw [split i]
        have alg (a p q y : ℝ) : a*p-(a*q+a^2*y) = a*(p-q-a*y) := by ring
        rw [alg,abs_mul]
        calc _ ≤ _ := e
             _ = L*|X i (x i)|^3 := by rw [show |X i (x i)|^3=|X i (x i)|^2*|X i (x i)| by ring, sq_abs]; ring)
    change |U-(mean W (fun x => X i (x i)*f (T i x) + X i (x i)^2*df (T i x)))| ≤ _ at e₂
    rw [mean_add, tzero, zero_add, tsecond, const_mul_mean,
      productWeight_mean_coordinate w (fun j a => |X j a|^3) wn i] at e₂
    change |U-V i*R|≤L*M i at e₂
    have tri := abs_sub_le (V i*mean W (fun x => df (S x))) (V i*R) U
    rw [abs_sub_comm (V i*R) U] at tri
    exact tri.trans (by linarith only [e₁,e₂])
  have sum := Finset.sum_le_sum (s:=univ) (fun i _ => one i)
  rw [← Finset.mul_sum] at sum
  have all := (Finset.abs_sum_le_sum_abs _ _).trans sum
  rw [sum_sub_distrib, ← Finset.sum_mul, unit, one_mul, ← mean_sum] at all
  have st : (fun x => ∑ i, X i (x i)*f (S x)) = fun x => S x*f (S x) := by
    funext x; rw [← Finset.sum_mul]
  rw [st, ← mean_sub] at all
  simp_rw [stein, mean_sub, mean_const W unitW] at all
  exact all

end Shellsort.F09.Stein
end
