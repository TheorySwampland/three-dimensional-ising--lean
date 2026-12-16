module

public import UniqueCFT.Lattice.Report.Arc.Far.Exterior
public import UniqueCFT.Lattice.Report.Arc.Far.OuterMark
public import UniqueCFT.Lattice.Report.Arc.Susceptibility
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The original algebra-valued expectation against a finite product
of marked points admits a uniform estimate in the separation scale.
The large-volume factor does not depend on the desired order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι τ : Type*} {B Y : Type} [CommRing B] [Algebra ℝ B]
    {s : Scale ι} {k : ι → ℕ} {u v : ι → Site} {J K : ι → Local B Y}

variable [FiniteDimensional ℝ B] [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y} {ℓ : Local B Y →ₗ[B] B}

theorem Framed.mean_error (h : Framed s u k J)
    (hu : Short s (fun i => latticeRadius (u i))) (hk : near s k)
    (hL : MeanContinuous ℓ) (hz : ∀ F ∈ Resampling.extended b w a q, ℓ F = 0)
    (hq : Resampling.RegularEnergy w a q) (l : B →ₗ[ℝ] ℝ) :
    ∃ p Q : ℕ, ∀ N : ℕ, ∀ V : Local B Y,
      FiniteOrder N p (fun m => Resampling.project b w a q m V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, s.gap i ^ N *
        |l (ℓ (Arc.prod B Y (J i) (shiftA B Y (u i) V)))| ≤ C * s.extent i ^ Q := by
  have he : ∀ F ∈ Resampling.extended b w a q, meanToMark ℓ F = 0 := by
    intro F hf
    rw [meanToMark,LinearMap.comp_apply,hz F hf,map_zero]
  simpa only [markToMean_apply] using h.remainder hu hk hL.scalar he hq (markToMean l)

theorem Sample.mean_error {C : ℝ} {A : ℕ} (g : ι → Sample τ C A)
    (h : Framed ((scale τ C A).pull g) (fun i => (g i).u) (fun i => (g i).width) J)
    (hL : MeanContinuous ℓ) (hz : ∀ F ∈ Resampling.extended b w a q, ℓ F = 0)
    (hq : Resampling.RegularEnergy w a q) (l : B →ₗ[ℝ] ℝ) :
    ∃ p Q : ℕ, ∀ N : ℕ, ∀ V : Local B Y,
      FiniteOrder N p (fun m => Resampling.project b w a q m V) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, (g i).R ^ N *
        |l (ℓ (Arc.prod B Y (J i) (shiftA B Y (g i).u V)))| ≤ D * (g i).H ^ Q :=
  h.mean_error ((short_u τ C A).pull g) ((near_width τ C A).pull g) hL hz hq l

end UniqueCFT.Report.Arc.Far
end

