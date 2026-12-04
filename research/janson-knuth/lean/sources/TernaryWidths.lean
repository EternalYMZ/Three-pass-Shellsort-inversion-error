import FourProbability

noncomputable section
open Finset
namespace Shellsort.JK.ThreePhase

private theorem nonzero_mod {h : ℕ} (hc : Nat.Coprime h 3) : h%3≠0 := by
  intro he
  have hd := Nat.dvd_of_mod_eq_zero he
  have e := Nat.gcd_eq_right hd
  change h.gcd 3=1 at hc
  omega

private theorem scale_eq {h : ℕ} (hc : Nat.Coprime h 3) (a b : ℕ) :
    a%3=b%3 ↔ (h*a)%3=(h*b)%3 := by
  have h0 := nonzero_mod hc
  have hz := Nat.mod_lt h (by decide : 0<3)
  have hm : h%3=1 ∨ h%3=2 := by omega
  rw [Nat.mul_mod h a,Nat.mul_mod h b]
  rcases hm with he | he <;> rw [he] <;> omega

private theorem rotated_site {h : ℕ} (hc : Nat.Coprime h 3) (s k : ℕ) :
    (h*(s+h*k))%3=(h*s+k)%3 := by
  have h0 := nonzero_mod hc
  have hz := Nat.mod_lt h (by decide : 0<3)
  have hh : (h*h)%3=1 := by
    rw [Nat.mul_mod]
    have hm : h%3=1 ∨ h%3=2 := by omega
    rcases hm with e | e <;> rw [e]
  rw [show h*(s+h*k)=h*s+(h*h)*k by ring,
    Nat.add_mod (h*s) ((h*h)*k),Nat.add_mod (h*s) k,Nat.mul_mod (h*h) k,hh,one_mul,Nat.mod_mod]

private theorem physical_colour_eq {h : ℕ} (hc : Nat.Coprime h 3) (s k o y d : ℕ) :
    (s+h*k)%3=(o+h*y+h*d)%3 ↔ color (h*s+k)=color (h*o+y+d) := by
  rw [show o+h*y+h*d=o+h*(y+d) by ring,scale_eq hc,rotated_site hc,rotated_site hc]
  simp only [Fin.ext_iff,color,add_assoc]

theorem physical_hit_one {h : ℕ} (hc : Nat.Coprime h 3) (o y s k : ℕ) (hne : s≠o) :
    pivotArcHit h 3 o 1 y s k = decide (color (h*s+k)=color (h*o+y+1)) := by
  simp only [pivotArcHit,pivotArcSites,range_one,image_singleton,mem_singleton,zero_add,and_iff_right hne]
  simp only [physical_colour_eq hc s k o y 1]

theorem physical_hit_two {h : ℕ} (hc : Nat.Coprime h 3) (o y s k : ℕ) (hne : s≠o) :
    pivotArcHit h 3 o 2 y s k = !(decide (color (h*s+k)=color (h*o+y))) := by
  have rng : range 2 = {0,1} := by decide
  simp only [pivotArcHit,pivotArcSites,rng,image_insert,image_singleton,mem_insert,mem_singleton,
    Nat.zero_add,and_iff_right hne]
  simp only [physical_colour_eq hc s k o y 1,physical_colour_eq hc s k o y 2]
  simp only [Fin.ext_iff,color]
  have a := Nat.mod_lt (h*s+k) (by decide : 0<3)
  have b := Nat.mod_lt (h*o+y) (by decide : 0<3)
  have equiv : ((h*s+k)%3=(h*o+y+1)%3 ∨ (h*s+k)%3=(h*o+y+2)%3) ↔
      (h*s+k)%3≠(h*o+y)%3 := by omega
  simp [equiv]

/-- Individually normalized hit probability for the true nonowner source, for
a single chosen target colour at a prescribed owner count and phase offset. -/
def singleProb {n m : ℕ} (i : Fin n) (t : ℝ) (y c : ℕ) (j : Fin m) : ℝ :=
  let h := m+1
  let o := ((positionChainEquiv n h (Nat.succ_pos m)) i).1
  let s := o.succAbove j
  residue t (sourceTrialLength (n/h) (n%h) s.val) (color (h*s.val)) (color (h*o.val+y+c))

theorem event_residue (L : ℕ) (t : ℝ) (s : ℕ) (j : Fin 3) :
    eventMarginal (bernoulliVectorWeight t L) (fun z => decide (color (s+bitCount z)=j)) =
      residue t L (color s) j := by
  rw [residue_is_product]
  unfold eventMarginal mean
  apply sum_congr rfl
  intro z _
  have e : color ((color s).val+bitCount z)=color (s+bitCount z) := by
    apply Fin.ext; simp [color,Nat.mod_add_mod]
  dsimp only
  rw [e]
  by_cases he : color (s+bitCount z)=j <;> simp [he]

private theorem event_complement {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ a, w a = 1)
    (e : α → Bool) :
    eventMarginal w (fun x => !(e x)) = 1 - eventMarginal w e := by
  have h : eventMarginal w (fun x => !(e x)) + eventMarginal w e = ∑ x, w x := by
    unfold eventMarginal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases he : e x <;> simp [he]
  linarith

theorem probability_one {n m : ℕ} (hc : Nat.Coprime (m+1) 3) (i : Fin n) (t : ℝ) (y : ℕ) (j : Fin m) :
    physicalHitProbability 3 1 i t y j = singleProb i t y 1 j := by
  let h := m+1
  let o := ((positionChainEquiv n h (Nat.succ_pos m)) i).1
  let s := o.succAbove j
  let L := sourceTrialLength (n/h) (n%h) s.val
  have ne : s.val ≠ o.val := fun e => Fin.succAbove_ne o j (Fin.ext e)
  change eventMarginal (bernoulliVectorWeight t L) (fun z => pivotArcHit h 3 o.val 1 y s.val (bitCount z)) = _
  calc _ = eventMarginal (bernoulliVectorWeight t L) (fun z => decide
         (color (h*s.val+bitCount z)=color (h*o.val+y+1))) := by
           congr 1
           funext z
           exact physical_hit_one hc o.val y s.val (bitCount z) ne
       _ = _ := event_residue _ _ _ _

theorem probability_two {n m : ℕ} (hc : Nat.Coprime (m+1) 3) (i : Fin n) (t : ℝ) (y : ℕ) (j : Fin m) :
    physicalHitProbability 3 2 i t y j = 1-singleProb i t y 0 j := by
  let h := m+1
  let o := ((positionChainEquiv n h (Nat.succ_pos m)) i).1
  let s := o.succAbove j
  let L := sourceTrialLength (n/h) (n%h) s.val
  have ne : s.val ≠ o.val := fun e => Fin.succAbove_ne o j (Fin.ext e)
  change eventMarginal (bernoulliVectorWeight t L) (fun z => pivotArcHit h 3 o.val 2 y s.val (bitCount z)) = _
  calc _ = eventMarginal (bernoulliVectorWeight t L) (fun z => !(decide
         (color (h*s.val+bitCount z)=color (h*o.val+y)))) := by
           congr 1
           funext z
           exact physical_hit_two hc o.val y s.val (bitCount z) ne
       _ = _ := by
         rw [event_complement _ (bernoulliVectorWeight_sum _ _),event_residue]
         rfl

private def flip (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun z := fun j => !(z j)
  invFun z := fun j => !(z j)
  left_inv z := by funext j; exact Bool.not_not _
  right_inv z := by funext j; exact Bool.not_not _

private theorem bitCount_flip (m : ℕ) (z : Fin m → Bool) :
    bitCount ((flip m) z) + bitCount z = m := by
  unfold bitCount
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j : Fin m, 1 := by
      apply sum_congr rfl
      intro j _
      change (if !(z j) then 1 else 0) + (if z j then 1 else 0) = 1
      cases z j <;> rfl
    _ = _ := by simp


def absoluteCost {m : ℕ} (p : Fin m → ℝ) (a : ℕ) : ℝ :=
  mean (productWeight (fun j => bernoulliWeight (p j))) (fun z => |(bitCount z:ℝ)-a|)

theorem complementary_cost {m a b : ℕ} (h : a+b=m) (p : Fin m → ℝ) :
    absoluteCost (fun j => 1-p j) b = absoluteCost p a := by
  unfold absoluteCost mean
  let G (z : Fin m → Bool) := productWeight (fun j => bernoulliWeight (1-p j)) z * |(bitCount z:ℝ)-b|
  change (∑ z, G z) = _
  rw [← (flip m).sum_comp G]
  apply sum_congr rfl
  intro z _
  have w : productWeight (fun j => bernoulliWeight (1-p j)) ((flip m) z) =
      productWeight (fun j => bernoulliWeight (p j)) z := by
    apply prod_congr rfl
    intro j _
    change bernoulliWeight (1-p j) (!(z j)) = bernoulliWeight (p j) (z j)
    cases hx : z j <;> simp [bernoulliWeight]
  have hc : (bitCount ((flip m) z):ℝ) + bitCount z = m := by exact_mod_cast bitCount_flip m z
  have ab : (a:ℝ)+b=m := by exact_mod_cast h
  unfold G
  rw [w,show (bitCount ((flip m) z):ℝ)-b = -((bitCount z:ℝ)-a) by linarith,abs_neg]

/-- With the physical pivot exposed, use its original colour or its successor
as the only allowed target colour. -/
def singleWidth {n : ℕ} (m : ℕ) (i : Fin n) (t : ℝ) (shift : ℕ) :=
  let h := m+1
  let c := positionChainEquiv n h (Nat.succ_pos m) i
  mean (sourceCoordinateWeight h (n/h) (n%h) t c.1) fun a =>
    absoluteCost (singleProb i t (ownerBitCount c.2 a) shift : Fin m→ℝ) (h/3)

theorem actual_width_one {n m : ℕ} (hc : Nat.Coprime (m+1) 3) (i : Fin n) (t : ℝ) :
    physicalArcAtThreshold m 3 1 i t (fun k => |(k:ℝ)-(((m+1)*1/3:ℕ):ℝ)|) =
      singleWidth m i t 1 := by
  unfold physicalArcAtThreshold singleWidth
  dsimp only [mul_one]
  congr 1
  funext z
  simp_rw [probability_one hc]
  simp [absoluteCost]

theorem actual_width_two {n m : ℕ} (hc : Nat.Coprime (m+1) 3) (i : Fin n) (t : ℝ) :
    physicalArcAtThreshold m 3 2 i t (fun k => |(k:ℝ)-(((m+1)*2/3:ℕ):ℝ)|) =
      singleWidth m i t 0 := by
  unfold physicalArcAtThreshold singleWidth
  dsimp only
  congr 1
  funext z
  simp_rw [probability_two hc]
  apply complementary_cost
  have hz:=nonzero_mod hc
  omega

theorem reference_width_two {m : ℕ} (hc : Nat.Coprime (m+1) 3) :
    referenceArc (m+1) 3 2 = referenceArc (m+1) 3 1 := by
  change absoluteCost (fun _ : Fin m => 2/3) ((m+1)*2/3) =
    absoluteCost (fun _ : Fin m => 1/3) ((m+1)*1/3)
  rw [show (2:ℝ)/3=1-(1:ℝ)/3 by norm_num, Nat.mul_one]
  apply complementary_cost
  have hz:=nonzero_mod hc
  omega

end Shellsort.JK.ThreePhase
end
