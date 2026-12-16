module

public import UniqueCFT.Conformal.ObservationBoundRange
public import UniqueCFT.Lattice.ExternalField.PairedInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A common physical observation width on two independently sampled grids
gives both spatial visibility estimates used in the multiband argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {D I : Finset Site} {v : ↥D → E} {w : ↥I → E}
    {ν ν' : CriticalState} {p q : NormalizationTest} {a b Δ Δ' h k : ℝ}
    {P : Grid a} {Q : Grid b} {u u' : Point 2 → ℝ}


variable {m n r R : ℝ}

/-- Convert physical lengths to the units of the paired lattice grids. -/
theorem visibility_scale (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    {s : ℝ} (hs : 1 ≤ s) :
    2 * n⁻¹ + 8 * (2 * m⁻¹ + m⁻¹ * s) ≤ n⁻¹ * (24 * (1 + s * (r * n / (r * m)))) := by
  have he : n⁻¹ * (24 * (1 + s * (r * n / (r * m)))) =
      24 * n⁻¹ + 24 * (m⁻¹ * s) := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hs (inv_pos.mpr hm).le, inv_pos.mpr hn]

theorem SignalVectors.spatialRange_scaled
    {P : Grid m⁻¹} {Q : Grid n⁻¹}
    (hv : SignalVectors ν p P u Δ h L v) (hw : SignalVectors ν' q Q u' Δ' k L w)
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (hR : 0 ≤ R) (hh : |h| * R ≤ 1 / 8) (hk : |k| * R ≤ 1 / 8)
    (hu : ∀ x, u x ≠ 0 → ‖x‖ ≤ R) (hu' : ∀ x, u' x ≠ 0 → ‖x‖ ≤ R) :
    ∀ s : ℝ, 1 ≤ s → Gibbs.SpatialRange L v w s (24 * (1 + s * (r * n / (r * m)))) :=
  fun _ hs => hv.spatialRange_cube hw (inv_pos.mpr hm) (inv_pos.mpr hn) hR hh hk hu hu'
    (visibility_scale hm hn hr hs)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem SignalVectors.pairedInput
    {P : Grid m⁻¹} {Q : Grid n⁻¹}
    (hv : SignalVectors ν p P u Δ h L v) (hw : SignalVectors ν' q Q u' Δ' k L w)
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r)
    (hR : 0 ≤ R) (hh : |h| * R ≤ 1 / 8) (hk : |k| * R ≤ 1 / 8)
    (hu : ∀ x, u x ≠ 0 → ‖x‖ ≤ R) (hu' : ∀ x, u' x ≠ 0 → ‖x‖ ≤ R) :
    Mixing.PairedInput v w 24 (r * m) (r * n) :=
  Mixing.PairedInput.of_spatial hv.spatialCells hw.spatialCells
    (hv.spatialRange_scaled hw hm hn hr hR hh hk hu hu')
    (hw.spatialRange_scaled hv hn hm hr hR hk hh hu' hu)


end UniqueCFT.Observation.Spin
end
