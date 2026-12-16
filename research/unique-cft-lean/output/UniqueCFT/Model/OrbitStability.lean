module

public import UniqueCFT.Model.Orbit
import UniqueCFT.Limit.Mesh

/-! Stability of the logarithmic orbit under infinitesimal changes of time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection

/-- A time shift acts by multiplication by the exponential of its negative. -/
theorem magneticOrbit_tendsto_of_shifted_mesh {ν : CriticalState} {p : NormalizationTest}
    {μ : FieldLaw} {t s : ℕ → ℝ}
    (h : IsSubsequentialScalingLimit ν p
      (fun j => Real.exp (-(s j - t j)) * Real.exp (-(t j))) μ) :
    Tendsto (magneticOrbit ν p ∘ s) atTop (𝓝 (lawProfile μ)) := by
  apply Tendsto.congr _ ((continuous_lawProfile.tendsto μ).comp h.2)
  intro j
  have he : -(s j - t j) + -t j = -s j := by abel
  simp only [Function.comp_apply, magneticOrbit, ← Real.exp_add, he]

/-- The late orbit has the same limiting state along times whose difference
tends to zero. This uses mesh stability from both directions. -/
theorem magneticOrbit_stableTail (ν : CriticalState) (p : NormalizationTest) :
    StableTail (magneticOrbit ν p) := by
  intro t s x ht hx hst
  obtain ⟨μ, hμ, rfl⟩ := exists_law_of_magneticOrbit_tendsto ht hx
  have hr : Tendsto (fun j => Real.exp (-(s j - t j))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto _).comp hst.neg
  exact magneticOrbit_tendsto_of_shifted_mesh
    (transport_nearby hμ (fun _ => Real.exp_pos _) hr)

end UniqueCFT
end
