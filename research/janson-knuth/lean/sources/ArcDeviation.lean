import PhysicalDrift

noncomputable section
namespace Shellsort.JK.FirstError
open Finset
open scoped BigOperators

def deviation {n : ℕ} (N g ell : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  physicalArcAtThreshold N g ell i t (fun k => |(k:ℝ)-(((N+1)*ell/g:ℕ):ℝ)|) -
    referenceArc (N+1) g ell

theorem deviation_bound {n N : ℕ} (g ell : ℕ) (i : Fin n) (t δ : ℝ)
    (ht : t ∈ Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g)
    (hmix : ∀ y (s : Fin N), |physicalHitProbability g ell i t y s-(ell:ℝ)/g| ≤ δ) :
    |deviation N g ell i t| ≤ Real.sqrt (3*(N:ℝ)*δ) := by
  let h := N+1
  let o := ((positionChainEquiv n h (Nat.succ_pos N)) i).1
  let c := ((positionChainEquiv n h (Nat.succ_pos N)) i).2
  let w := sourceCoordinateWeight h (n/h) (n%h) t o
  let K : ℝ := ((h*ell/g:ℕ):ℝ)
  let q : ℝ := (ell:ℝ)/g
  let reward := fun (z : Fin N → Bool) => |(bitCount z : ℝ)-K|
  let p := fun a (s : Fin N) => physicalHitProbability g ell i t (ownerBitCount c a) s
  let F := fun a => mean (productWeight fun s => bernoulliWeight (p a s)) reward
  let R := referenceArc h g ell
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have qok : q ∈ Set.Icc 0 1 := ⟨div_nonneg (by positivity) gp.le,
    (div_le_one gp).mpr (by exact_mod_cast hl.le)⟩
  have each (a) : |F a-R| ≤ Real.sqrt (3*(N:ℝ)*δ) :=
    bernoulli_arc_coupling (p a) q δ K (fun s => physicalHitProbability_mem_unit g ell i t ht _ s)
      qok (hmix _) (physical_hit_drift g ell i _ t ht hg hc hl)
  have norm := sourceCoordinateWeight_sum h (n/h) (n%h) t o
  have pos := sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht o
  have H := prefix_mean_bounds w (fun a => F a-R) pos norm _ _ (fun a => abs_le.mp (each a))
  rw [mean_sub, mean_const w norm] at H
  exact abs_le.mpr H

theorem deviation_unit {n N : ℕ} (g ell : ℕ) (i : Fin n) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (hg : 0<g) (hc : (N+1).Coprime g) (hl : ell<g) :
    |deviation N g ell i t| ≤ Real.sqrt 3 * Real.sqrt N := by
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have q0 : 0≤(ell:ℝ)/g := by positivity
  have q1 : (ell:ℝ)/g≤1 := (div_le_one gp).mpr (by exact_mod_cast hl.le)
  have H := deviation_bound g ell i t 1 ht hg hc hl (fun y s => by
    obtain ⟨lo,hi⟩ := physicalHitProbability_mem_unit g ell i t ht y s
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  simpa only [mul_one,Real.sqrt_mul (by norm_num : (0:ℝ)≤3)] using H

private theorem continuous_arc {n : ℕ} (N g ell : ℕ) (i : Fin n) (f : ℕ → ℝ) :
    Continuous (fun t => physicalArcAtThreshold N g ell i t f) := by
  simp_rw [← physicalArc_threshold_law]
  exact bernoulli_product_mean_continuous _

theorem continuous_deviation {n : ℕ} (N g ell : ℕ) (i : Fin n) :
    Continuous (deviation N g ell i) := by
  unfold deviation
  exact (continuous_arc N g ell i _).sub continuous_const

theorem integral_deviation {n : ℕ} (N g ell : ℕ) (i : Fin n) :
    (∫ t : ℝ in 0..1, deviation N g ell i t) = observedArc (N+1) g ell i-referenceArc (N+1) g ell := by
  let f := fun k : ℕ => |(k:ℝ)-(((N+1)*ell/g:ℕ):ℝ)|
  have C : Continuous (fun t => physicalArcAtThreshold N g ell i t f) := continuous_arc N g ell i f
  unfold deviation
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,←uniform_arc_physical_integral]
  simp [observedArc,f]

end Shellsort.JK.FirstError
end