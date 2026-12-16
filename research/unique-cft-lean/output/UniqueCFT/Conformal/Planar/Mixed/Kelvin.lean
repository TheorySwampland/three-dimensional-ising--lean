module

public import UniqueCFT.Conformal.Kelvin.Net
public import UniqueCFT.Lattice.Planar.Mixed.Puncture

/-! A common inversion on quantum and classical planar data,
including unbounded regions and windows meeting the pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open Geometry.Wedge MeasureTheory Coupling Narrow Set Entropy.Planar
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V : Set ℂ} {φ : TemperedField ≃ᵐ TemperedField} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)

theorem puncture_preimage (he : ∀ z : ℂ, z ≠ 0 → (z ∈ V ↔ Geometry.Kelvin.inv z ∈ U)) :
    V \ {0} = Geometry.Kelvin.inv ⁻¹' (U \ {0}) := by
  ext z
  by_cases h : z = 0
  · simp [h]
  have hz : Geometry.Kelvin.inv z ≠ 0 := fun ht =>
    h (Geometry.Kelvin.involutive.injective (ht.trans Geometry.Kelvin.inv_zero.symm))
  simp [h,hz,he z h]

variable (hφ : φ.symm = φ) (ht : AETransport globalGerm μ.toMeasure φ)
    (hg : ∀ A : Set ℂ, CurveCover (frontier A) →
      Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' A)) (localGerm A) φ)

include hμ hφ hg

theorem punctured_net (hu : 0 ∉ U) :
    D.net (Geometry.Kelvin.inv ⁻¹' U) = conjugate ht.motion (D.net U) := by
  have hv : 0 ∉ Geometry.Kelvin.inv ⁻¹' U := by simpa using hu
  apply le_antisymm
  · apply D.system.net_le.mpr
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Patch.kelvin_surjective j (fun h => hv (hj h))
    rw [stage hμ hφ ht hg D i hi]
    exact conjugate_mono ht.motion (D.system.stage_le (i := i) ((i.kelvin_in hi).mp hj))
  rw [conjugate_le]
  apply D.system.net_le.mpr
  intro i hi
  have hh : 0 ∉ closure i.window := fun hz => hu (hi hz)
  rw [← conjugate_le,← stage hμ hφ ht hg D i hh]
  exact D.system.stage_le (i := i.kelvin hh) ((i.kelvin_in hh).mpr hi)

theorem window_net (hu : IsOpen U) (hv : IsOpen V)
    (he : ∀ z : ℂ, z ≠ 0 → (z ∈ V ↔ Geometry.Kelvin.inv z ∈ U)) :
    D.net V = conjugate ht.motion (D.net U) := by
  rw [← D.net_puncture hμ hu 0,← D.net_puncture hμ hv 0,puncture_preimage he]
  exact punctured_net hμ D hφ ht hg (fun h => h.2 rfl)

theorem window_diagonal (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (he : ∀ z : ℂ, z ≠ 0 → (z ∈ V ↔ Geometry.Kelvin.inv z ∈ U)) :
    diagonal μ V = conjugate ht.motion (diagonal μ U) := by
  rw [← diagonal_puncture hμ hu 0,← diagonal_puncture hμ hv 0]
  apply ht.conjugate_diagonal
  · rw [puncture_preimage he]
    exact hg _ (frontier_puncture hu 0)
  · have h := hg _ (frontier_puncture hv 0)
    rw [hφ,puncture_preimage he]
    rwa [puncture_preimage he,Geometry.Kelvin.preimage_preimage] at h

omit hφ hg in
theorem mixed_motion (hcf : IsConformalField μ Δ) :
    ∃ u : Motion (Space globalGerm μ.toMeasure), u (vacuum globalGerm μ.toMeasure) =
      vacuum globalGerm μ.toMeasure ∧ ∀ U V : Set ℂ,
        (∀ z : ℂ, z ≠ 0 → (z ∈ V ↔ Geometry.Kelvin.inv z ∈ U)) →
        (IsOpen U → IsOpen V → D.net V = conjugate u (D.net U)) ∧
        (CurveCover (frontier U) → CurveCover (frontier V) →
          diagonal μ V = conjugate u (diagonal μ U)) := by
  obtain ⟨ψ,hψ,t,hm⟩ := germs hμ hcf
  exact ⟨t.motion,t.vacuum_fixed,fun U V he =>
    ⟨fun hu hv => window_net hμ D hψ t hm hu hv he,
      fun hu hv => window_diagonal hμ hψ t hm hu hv he⟩⟩

end UniqueCFT.Kelvin
end
