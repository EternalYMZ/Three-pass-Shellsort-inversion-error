import ReviewJK.ArcAssembly
import Mathlib.Data.Nat.Dist

/-! The width-reflection bound on one actual marked state. -/
noncomputable section
open scoped BigOperators
namespace Shellsort.JK.Families

theorem reflected_targets {h g w : ℕ} (hg : 0 < g) (hc : Nat.Coprime h g)
    (hw : 0 < w) (hW : w < g) :
    h*w/g + h*(g-w)/g = h-1 := by
  have hs : h*w + h*(g-w) = h*g := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hW.le]
  have hn : (h*w)%g ≠ 0 := by
    intro he
    have hdiv := hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero he)
    exact (not_le_of_gt hW) (Nat.le_of_dvd hw hdiv)
  have carry : g ≤ (h*w)%g + (h*(g-w))%g := by
    by_contra! ht
    have ha := Nat.add_mod (h*w) (h*(g-w)) g
    rw [hs, Nat.mul_mod_left, Nat.mod_eq_of_lt ht] at ha
    omega
  have hdiv := Nat.add_div (a:=h*w) (b:=h*(g-w)) hg
  rw [hs, Nat.mul_div_left _ hg, ite_eq_left carry] at hdiv
  exact (Nat.add_sub_cancel (h*w/g+h*(g-w)/g) 1).symm.trans
    (congrArg (fun z : ℕ => z-1) hdiv.symm)

theorem monotone_pair_cap {a b u v m : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (huv : u ≤ v) (hs : u+v=m) : Nat.dist a u + Nat.dist b v ≤ m := by
  unfold Nat.dist
  omega

theorem discrete_cost_cap {h g : ℕ} (hg : 0 < g) (hc : Nat.Coprime h g) (N : ℕ → ℕ)
    (hN : Monotone N) (hcap : ∀ w, N w ≤ h-1) :
    2 * (∑ w ∈ (Finset.range g).erase 0, Nat.dist (N w) (h*w/g)) ≤ (h-1)*(g-1) := by
  classical
  let W := (Finset.range g).erase 0
  let F (w : ℕ) := Nat.dist (N w) (h*w/g)
  have mem {w : ℕ} : w ∈ W ↔ 0 < w ∧ w < g := by
    simp [W, Nat.pos_iff_ne_zero]
  have rev {w : ℕ} (hw : w ∈ W) : g-w ∈ W := by
    obtain ⟨h₁,h₂⟩ := mem.mp hw
    apply mem.mpr
    omega
  have reflect : (∑ w ∈ W, F w) = ∑ w ∈ W, F (g-w) := by
    apply Finset.sum_bij (fun i _ => g-i)
    · exact fun _ hi => rev hi
    · intro i hi j hj hij
      have h₁ := (mem.mp hi).2
      have h₂ := (mem.mp hj).2
      omega
    · intro j hj
      exact ⟨g-j, rev hj, by have := (mem.mp hj).2; omega⟩
    · intro i hi
      have := (mem.mp hi).2
      simp [show g-(g-i)=i by omega]
  have point (i : ℕ) (hi : i ∈ W) : F i + F (g-i) ≤ h-1 := by
    obtain ⟨h₁,h₂⟩ := mem.mp hi
    have e := reflected_targets hg hc h₁ h₂
    rcases le_total i (g-i) with hl | hr
    · exact monotone_pair_cap (hN hl) (hcap _) (Nat.div_le_div_right (Nat.mul_le_mul_left h hl)) e
    · rw [add_comm] at e ⊢
      exact monotone_pair_cap (hN hr) (hcap _) (Nat.div_le_div_right (Nat.mul_le_mul_left h hr)) e
  change 2 * (∑ w ∈ W, F w) ≤ _
  calc
    _ = (∑ w ∈ W, F w) + ∑ w ∈ W, F (g-w) := by rw [← reflect, two_mul]
    _ = ∑ w ∈ W, (F w + F (g-w)) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _ ∈ W, (h-1) := Finset.sum_le_sum point
    _ = _ := by simp [W, Finset.card_erase_of_mem (Finset.mem_range.mpr hg), mul_comm]

theorem tagged_count_mono {n : ℕ} (h g : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    Monotone (fun w => taggedSubsetArcCount h g w i B) := by
  intro u v huv
  unfold taggedSubsetArcCount bitCount
  apply Finset.sum_le_sum
  intro s _
  have subset : pivotArcSites h g (i.val%h) u (chainLowerCount B h (i.val%h)) ⊆
      pivotArcSites h g (i.val%h) v (chainLowerCount B h (i.val%h)) :=
    Finset.image_mono _ (Finset.range_mono huv)
  by_cases he : s.val ≠ i.val%h ∧ (s.val+h*chainLowerCount B h s.val)%g ∈
      pivotArcSites h g (i.val%h) u (chainLowerCount B h (i.val%h))
  · simp [pivotArcHit, he, subset he.2]
  · simp [pivotArcHit, he]

theorem tagged_count_cap {n h : ℕ} (hh : 0 < h) (g w : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    taggedSubsetArcCount h g w i B ≤ h-1 := by
  classical
  let o : Fin h := ⟨i.val%h, Nat.mod_lt _ hh⟩
  let bit (s : Fin h) : ℕ := if pivotArcHit h g (i.val%h) w
      (chainLowerCount B h (i.val%h)) s.val (chainLowerCount B h s.val) then 1 else 0
  have zero : bit o = 0 := by simp [bit,o,pivotArcHit]
  have id := Finset.sum_erase_add (Finset.univ : Finset (Fin h)) bit (Finset.mem_univ o)
  rw [zero, Nat.add_zero] at id
  change (∑ s : Fin h, bit s) ≤ h-1
  rw [← id]
  calc
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin h)).erase o, 1 := Finset.sum_le_sum (fun s _ => by
      dsimp [bit]
      split <;> omega)
    _ = _ := by simp

/-- Applies to all physical lower subsets, including the empty subset. -/
theorem tagged_reward_cap {n h g : ℕ} (hh : 0 < h) (hg : 0 < g) (hc : Nat.Coprime h g)
    (i : Fin n) (B : Finset (Fin n)) :
    2 * (∑ w ∈ (Finset.range g).erase 0, Nat.dist
      (taggedSubsetArcCount h g w i B) (h*w/g)) ≤ (h-1)*(g-1) :=
  discrete_cost_cap hg hc _ (tagged_count_mono h g i B) (fun w => tagged_count_cap hh g w i B)

end Shellsort.JK.Families

