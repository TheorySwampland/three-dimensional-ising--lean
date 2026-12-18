module

public import StressTensor.Mirror.Extract
public import StressTensor.Kernel.Transfer
public import StressTensor.Shear.CubeLine

/-!
# Compact two-input transfer from the common magnetic law

The same extracted inputs work simultaneously for every B > 1.
There is no choice of independent samples at different outer radii.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.Foundation UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open KernelScale (space)
open Shear (cube)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {u v : ℕ → Ambient ν} {t : ℕ → ℝ} {x : Lp ℝ 2 μ.toMeasure} {k : Frame}

/-- All larger-radius forecasts of one sequence in the actual coupling. -/
def AllRadii (r : Realization ν p (fun j => (t j)⁻¹) μ) (u : ℕ → Ambient ν)
    (x : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∀ B : ℝ, 1 < B → Tendsto (fun j => lifted r j (Q ν (B * t j) (u j)))
    atTop (𝓝 (bulkMap μ (cube B x)))

theorem unitRim_limit (r : Realization ν p (fun j => (t j)⁻¹) μ) (hc : Kernel.Cubic r)
    (hu : ∀ j, u j ∈ unitRim ν k (t j)) (hw : WeakReading r u x) :
    x ∈ space μ (Metric.ball (0 : Point 2) 2) ∧ AllRadii r u x := by
  have hl (j : ℕ) : ∃ F, SpinLocal (rim (1 / (t j)⁻¹)) F ∧ u j =ᵐ[ν.val.toMeasure] F := by
    rw [div_inv_eq_mul, one_mul]
    obtain ⟨F, hF, _, he⟩ := (hu j).1
    exact ⟨F, hF, he⟩
  have hb (j : ℕ) := (hu j).2
  refine ⟨hc.rim_mem hb hl hw one_lt_two, fun B hB => ?_⟩
  exact (hc.rim_limit hb hl hw hB).congr fun j => by rw [div_inv_eq_mul]

/-- Any pair of moving unit shell readings admits simultaneous continuum
limits. The sector and the input norm estimates are preserved. -/
theorem pair_limit (hμ : IsSubsequentialScalingLimit ν p b μ)
    (hf : IsFullScalingLimit ν p μ)
    (hc : ∀ {a : ℕ → ℝ} (r : Realization ν p a μ), Kernel.Cubic r)
    (ht : Tendsto t atTop atTop)
    (hu : ∀ j, u j ∈ unitRim ν k (t j)) (hv : ∀ j, v j ∈ unitRim ν k (t j)) :
    ∃ (w : ℕ → ℕ) (x y : Lp ℝ 2 μ.toMeasure), Tendsto w atTop atTop ∧
      (‖x‖ ≤ 1 ∧ x ∈ space μ (Metric.ball (0 : Point 2) 2) ∧ LocalCharacter hμ k x) ∧
      (‖y‖ ≤ 1 ∧ y ∈ space μ (Metric.ball (0 : Point 2) 2) ∧ LocalCharacter hμ k y) ∧
      ∀ B : ℝ, 1 < B →
        Tendsto (fun j => ‖Q ν (B*t (w j)) (v (w j))‖) atTop (𝓝 ‖cube B y‖) ∧
        ∀ d : ℝ, Tendsto (fun j => ‖Q ν (B*t (w j)) (u (w j)) -
          d • Q ν (B*t (w j)) (v (w j))‖) atTop (𝓝 ‖cube B x - d • cube B y‖) := by
  obtain ⟨w, r, x, y, hw, hx, hy, hu', hv'⟩ := extract_pair (ν := ν) hf ht
    (u := u) (v := v) (fun j => (hu j).2) (fun j => (hv j).2)
  have hs (j : ℕ) : (u ∘ w) j ∈ unitRim ν k ((t ∘ w) j) := hu _
  have hs' (j : ℕ) : (v ∘ w) j ∈ unitRim ν k ((t ∘ w) j) := hv _
  obtain ⟨hxl, hx'⟩ := unitRim_limit (t := t ∘ w) r (hc r) hs hu'
  obtain ⟨hyl, hy'⟩ := unitRim_limit (t := t ∘ w) r (hc r) hs' hv'
  refine ⟨w, x, y, hw, ⟨hx, hxl, weak_sector hμ r hu' hs⟩,
    ⟨hy, hyl, weak_sector hμ r hv' hs'⟩, fun B hB => ⟨?_, fun d => ?_⟩⟩
  · simpa only [Function.comp_apply, LinearIsometry.norm_map] using (hy' B hB).norm
  · have h := ((hx' B hB).sub ((hy' B hB).const_smul d)).norm
    simpa only [Function.comp_apply, ← map_smul, ← map_sub, LinearIsometry.norm_map] using h

end StressTensor.Mirror
end
