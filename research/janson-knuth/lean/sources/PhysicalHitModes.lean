import HitFourier
import Shellsort.SourceArcBlocks

noncomputable section
namespace Shellsort.JK.FirstError
open Finset Shellsort.JK.Mode Shellsort.JK.Spectrum
open scoped BigOperators
variable {g : ℕ} [NeZero g]

private def intervalSet (g ell : ℕ) := (range ell).image (fun a : ℕ => (a:ZMod g))

private theorem intervalSet_mem (ell : ℕ) (hl : ell ≤ g) (x : ZMod g) :
    x ∈ intervalSet g ell ↔ x.val < ell := by
  constructor
  · rintro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hl)] using mem_range.mp ha
  · intro hx
    exact mem_image.mpr ⟨x.val,mem_range.mpr hx,ZMod.natCast_zmod_val x⟩

private theorem interval_zero_mode (ell : ℕ) (hl : ell ≤ g) :
    hitMode (fun x : ZMod g => decide (x ∈ intervalSet g ell)) 0 = (ell : ℂ)/(g : ℂ) := by
  have cardA : (intervalSet g ell).card = ell := by
    calc
      _ = (range ell).card := by
        unfold intervalSet
        apply card_image_of_injOn
        intro a ha b hb he
        have hvals := (ZMod.natCast_eq_natCast_iff' a b g).mp he
        simpa only [Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le hl),
          Nat.mod_eq_of_lt ((mem_range.mp hb).trans_le hl)] using hvals
      _ = _ := card_range ell
  change (∑ x, if decide (x ∈ intervalSet g ell) then weight 0 x else 0) = _
  simp only [decide_eq_true_eq,weight,mul_zero,neg_zero,AddChar.map_zero_eq_one,mul_one]
  rw [←sum_filter]
  have e : univ.filter (fun x : ZMod g => x ∈ intervalSet g ell) = intervalSet g ell := by ext; simp
  rw [e,sum_const,cardA,nsmul_eq_mul,div_eq_mul_inv]

private theorem canonical_modes (ell m s : ℕ) (hl : ell ≤ g) (t : ℝ) :
    |canonicalArcProb g ell m t s - (ell:ℝ)/g| ≤
      (∑ k ∈ (univ : Finset (ZMod g)).erase 0, Real.exp (-(m:ℝ)*t*(1-t)*attenuation k))/2 := by
  let H := fun x : ZMod g => decide (x ∈ intervalSet g ell)
  have eq : canonicalArcProb g ell m t s = walk H (s:ZMod g) t m := by
    unfold canonicalArcProb walk
    simp only [H,decide_eq_true_eq,intervalSet_mem ell hl,←Nat.cast_add,ZMod.val_natCast]
  have h := walk_fourier_error H (s:ZMod g) t m
  rw [←eq,show hitMode H 0=(ell:ℂ)/(g:ℂ) from interval_zero_mode ell hl] at h
  simpa only [←Complex.ofReal_natCast, ←Complex.ofReal_div, ←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using h

private theorem full_modes (h o ell y m s : ℕ) (hc : Nat.Coprime h g) (hl : ell ≤ g) (t : ℝ) :
    |fullArcMarginal h g o ell y m s t - (ell:ℝ)/g| ≤
      (∑ k ∈ (univ : Finset (ZMod g)).erase 0, Real.exp (-(m:ℝ)*t*(1-t)*attenuation k))/2 := by
  have gp : 0<g := Nat.pos_of_ne_zero (NeZero.ne _)
  let f (a : Fin g) : Fin g := ⟨(o+h*y+h+h*a.val)%g,Nat.mod_lt _ gp⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    have e := (coprime_affine_mod_eq_iff h g (o+h*y+h) a.val b.val hc).mp (congrArg Fin.val eq)
    simpa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using e
  obtain ⟨a,ha⟩ := ((Finite.injective_iff_bijective.mp inj).2 ⟨s%g,Nat.mod_lt _ gp⟩)
  have he := congrArg Fin.val ha
  have same : fullArcMarginal h g o ell y m s t = fullArcMarginal h g o ell y m (s%g) t := by
    simp only [fullArcMarginal,Nat.mod_add_mod]
  rw [same, ←show (o+h*y+h+h*a.val)%g = s%g from he,
    fullArcMarginal_affine h g o ell y m a.val t hc hl]
  exact canonical_modes ell m a.val hl t

/-- Uniform cyclic mode envelope for each true nonowner Bernoulli marginal,
including the long-prefix length and the owner-dependent shift. -/
theorem physical_hit_modes {n N : ℕ} (g ell : ℕ) [NeZero g] (i : Fin n) (y : ℕ)
    (s : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 1) (hc : Nat.Coprime (N+1) g) (hl : ell≤g) :
    |physicalHitProbability g ell i t y s - (ell:ℝ)/g| ≤
      (∑ k ∈ (univ : Finset (ZMod g)).erase 0,
        Real.exp (-(n/(N+1):ℕ)*t*(1-t)*attenuation k))/2 := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let j := o.succAbove s
  let L := sourceTrialLength (n/h) (n%h) j.val
  have hne : j.val ≠ o.val := fun he => (Fin.succAbove_ne o s) (Fin.ext he)
  have phys : physicalHitProbability g ell i t y s = fullArcMarginal h g o.val ell y L j.val t := by
    change eventMarginal (bernoulliVectorWeight t L)
        (fun z => pivotArcHit h g o.val ell y j.val (bitCount z)) =
      fullArcMarginal h g o.val ell y L j.val t
    unfold eventMarginal fullArcMarginal mean
    apply sum_congr rfl
    intro z _
    by_cases hz : (j.val+h*bitCount z)%g ∈ pivotArcSites h g o.val ell y <;> simp [pivotArcHit,hne,hz]
  rw [phys]
  apply (full_modes h o.val ell y L j.val hc hl t).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro k _
  apply Real.exp_le_exp.mpr
  have len : n/h ≤ L := by dsimp [L,sourceTrialLength]; split <;> omega
  have le' : ((n/h:ℕ):ℝ) ≤ (L:ℝ) := by exact_mod_cast len
  have pos := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (attenuation_nonneg k)
  dsimp [h] at le'
  nlinarith [mul_nonneg (sub_nonneg.mpr le') pos]

end Shellsort.JK.FirstError
end
