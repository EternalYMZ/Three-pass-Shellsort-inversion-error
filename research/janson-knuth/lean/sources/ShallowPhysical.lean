import ShallowMoments

noncomputable section
namespace Shellsort.JK
open Finset Real FirstError
open scoped BigOperators

/-- Two simultaneous bounds, obtained before integrating over the original
tag's threshold. The low-threshold term uses the largest true source length. -/
theorem shallow_deviation_bounds {n N : ℕ} (hN : 0<N) (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t∈Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) :
    deviation N g ell i t ≤ 3 ∧
    deviation N g ell i t ≤ sqrt ((N:ℝ)*(((n/(N+1):ℕ):ℝ)+1)*t)+3-referenceArc (N+1) g ell := by
  let h := N+1
  let c := positionChainEquiv n h (Nat.succ_pos N) i
  let w := sourceCoordinateWeight h (n/h) (n%h) t c.1
  let K : ℝ := ((h*ell/g:ℕ):ℝ)
  let q : ℝ := ell/g
  let L : ℝ := ((n/h:ℕ):ℝ)+1
  let p := fun a (s : Fin N) => physicalHitProbability g ell i t (ownerBitCount c.2 a) s
  let F := fun a => mean (productWeight (fun s => bernoulliWeight (p a s)))
    (fun z => |(bitCount z:ℝ)-K|)
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have qok : q∈Set.Icc 0 1 := ⟨by dsimp [q]; positivity,
    (div_le_one gp).mpr (by exact_mod_cast hl.le)⟩
  let R := referenceArc h g ell
  have p01 (a) (s : Fin N) : p a s ∈ Set.Icc 0 1 := physicalHitProbability_mem_unit g ell i t ht _ s
  have pd (a) : |∑ s, (p a s-q)| ≤ 2 := physical_hit_drift g ell i _ t ht hg hc hl
  have lo : K ≤ (N+1:ℝ)*q := by
    dsimp [K,q,h]; rw [← mul_div_assoc]
    apply (le_div_iff₀ gp).mpr
    exact_mod_cast Nat.div_mul_le_self ((N+1)*ell) g
  have hi : (N+1:ℝ)*q ≤ K+1 := by
    dsimp [K,q,h]; rw [← mul_div_assoc]
    apply (div_le_iff₀ gp).mpr
    exact_mod_cast (Nat.lt_mul_div_succ ((N+1)*ell) hg).le.trans_eq (Nat.mul_comm _ _)
  have dr (a) : |(∑ s, p a s)-K|≤3 := by
    have e := abs_le.mp (pd a)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    apply abs_le.mpr
    constructor <;> nlinarith only [e.1,e.2,lo,hi,qok.1,qok.2]
  have vr (a) : ∑ s, (p a s)*(1-p a s) ≤ (N:ℝ)*L*t := by
    have e := sum_le_sum (s:=univ) (fun s _ =>
      physical_hit_variance_small g ell i t ht (ownerBitCount c.2 a) (s:Fin N))
    change (∑ s, (p a s)*(1-p a s)) ≤ ∑ _s : Fin N, L*t at e
    simpa [mul_assoc] using e
  have e₁ (a) : F a ≤ R+3 := bernoulli_drift_upper (p a) q K hN (p01 a) qok (pd a)
  have e₂ (a) : F a ≤ sqrt ((N:ℝ)*L*t)+3 := bernoulli_abs_of_variance (p a) (p01 a) K 3 _ (dr a) (vr a)
  have norm := sourceCoordinateWeight_sum h (n/h) (n%h) t c.1
  have pos := sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht c.1
  have a := (phaseMean_mono w pos e₁).trans_eq (mean_const w norm _)
  have b := (phaseMean_mono w pos e₂).trans_eq (mean_const w norm _)
  change mean w F-R ≤ 3 ∧ mean w F-R ≤ sqrt ((N:ℝ)*L*t)+3-R
  exact ⟨by linarith only [a],by linarith only [b]⟩

end Shellsort.JK
