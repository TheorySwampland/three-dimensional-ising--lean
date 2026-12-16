module

public import UniqueCFT.Model.OrbitStability
public import UniqueCFT.Limit.Orbit
public import UniqueCFT.Selection.Chart

/-! The orbit at bounded time shifts. A fixed magnetic field is unchanged
even when the shifts oscillate in a compact interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Topology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Selection

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {t s : ℕ → ℝ} {d Δ : ℝ}

/-- The profile a fixed time away from a converging sequence of states.
The time shifts are allowed to tend to the given offset. -/
theorem magneticOrbit_tendsto_of_offset (ht : Tendsto t atTop atTop)
    (hx : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)))
    (hd : Tendsto (fun j => s j - t j) atTop (𝓝 d)) :
    Tendsto (magneticOrbit ν p ∘ s) atTop
      (𝓝 (lawProfile (transportLaw p μ (Real.exp (-d)) (Real.exp_pos _)))) := by
  have hμ := (isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hx
  have hr : Tendsto (fun j => Real.exp (-(s j - t j))) atTop (𝓝 (Real.exp (-d))) :=
    (Real.continuous_exp.tendsto _).comp hd.neg
  exact magneticOrbit_tendsto_of_shifted_mesh
    (transport_limit hμ (fun _ => Real.exp_pos _) (Real.exp_pos _) hr)

/-- A scale-covariant tangent is unchanged by all bounded time displacements,
without any convergence of the displacements themselves. -/
theorem magneticOrbit_tendsto_of_bounded_shift (ht : Tendsto t atTop atTop)
    (hx : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)))
    (hs : IsScaleCovariant μ Δ) (hb : ∃ C : ℝ, ∀ᶠ j in atTop, |s j - t j| ≤ C) :
    Tendsto (magneticOrbit ν p ∘ s) atTop (𝓝 (lawProfile μ)) := by
  have hμ := (isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hx
  obtain ⟨C, hC⟩ := hb
  apply tendsto_of_subseq_tendsto
  intro u hu
  have hmem : ∀ᶠ j in atTop, s (u j) - t (u j) ∈ Set.Icc (-C) C :=
    (hu.eventually hC).mono fun _ h => abs_le.mp h
  obtain ⟨d, _, k, hk, hd⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  have hr : Tendsto (fun j => Real.exp (-(s (u (k j)) - t (u (k j))))) atTop
      (𝓝 (Real.exp (-d))) := (Real.continuous_exp.tendsto _).comp hd.neg
  refine ⟨k, magneticOrbit_tendsto_of_shifted_mesh (s := s ∘ u ∘ k) (t := t ∘ u ∘ k) ?_⟩
  exact transport_fixed (reindex_limit hμ (hu.comp hk.tendsto_atTop))
    (fun _ => Real.exp_pos _) (Real.exp_pos _) hr hs

/-- The selection argument needs bounded-shift stability only on its chosen
set G. The scaling dimension may depend on the chosen field. -/
theorem magneticOrbit_stableOn {G : Set LawProfile}
    (hg : ∀ x ∈ G, ∃ (μ : FieldLaw) (Δ : ℝ), lawProfile μ = x ∧ IsScaleCovariant μ Δ) :
    StableOn (magneticOrbit ν p) G := by
  intro t s x hx ht hlim hb
  obtain ⟨μ, Δ, rfl, hs⟩ := hg x hx
  exact magneticOrbit_tendsto_of_bounded_shift ht hlim hs hb

end UniqueCFT
end
