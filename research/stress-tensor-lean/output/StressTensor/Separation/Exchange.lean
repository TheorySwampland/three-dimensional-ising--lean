module

public import StressTensor.Separation.Angular
public import StressTensor.Separation.Taylor

/-! The radial and angular selectors commute on uniformly bounded
frequency ranges. No continuity of either algebraic selector is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Unitarity
open scoped Topology

theorem Frequencies.reconstruct {d : ℝ} {f : ℝ → ℂ} (hf : Frequencies d f) (t : ℝ) :
    f t = ∑ k ∈ band d, extract k f * wave k t := by
  obtain ⟨c,hc⟩ := hf
  nth_rw 1 [hc]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [funext hc, extract_sum _ _ (fun j t => c j * wave j t)]
  simp only [extract_const_mul, extract_wave, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', hk, ite_true]

theorem extract_radial {d : ℝ} {f : ℝ → ℝ → ℂ}
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, Frequencies d (f r)) (k : ℤ) (n : ℝ) :
    extract k (fun t => radialCoefficient n (fun r => f r t)) =
      radialCoefficient n (fun r => extract k (f r)) := by
  have h (t : ℝ) : radialCoefficient n (fun r => f r t) =
      ∑ j ∈ band d, radialCoefficient n (fun r => extract j (f r)) * wave j t := by
    rw [radial_congr (f := fun r => f r t)
      (g := fun r => ∑ j ∈ band d, extract j (f r) * wave j t)
      (hf.mono fun r hr => hr.reconstruct t)]
    rw [radial_sum _ _ (fun j r => extract j (f r) * wave j t)]
    simp only [radial_mul_const]
  simp_rw [h]
  rw [extract_sum _ _ (fun j t => radialCoefficient n (fun r => extract j (f r)) * wave j t)]
  simp only [extract_const_mul, extract_wave, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split
  · rfl
  next hk =>
    rw [radial_congr (g := 0) (hf.mono fun r hr =>
      hr.extract_zero (le_of_not_gt (mt mem_band.mpr hk))), map_zero]

theorem radial_eventually_zero {f : ℝ → ℂ} (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, f r = 0) (n : ℝ) :
    radialCoefficient n f = 0 := (radial_congr (g := 0) hf).trans (map_zero _)

end StressTensor.Separation
end
