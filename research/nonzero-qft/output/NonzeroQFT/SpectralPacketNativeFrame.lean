module

public import NonzeroQFT.SpectralPacketFrame
public import NonzeroQFT.SpectralPacketRepresentation

/-! Simultaneous joint spectral representation in the coordinate and both diagonal frames. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Each coordinate axis, or an ordered pair of distinct axes with a choice of diagonal. -/
abbrev NativePacketAxis := Fin 3 ⊕ ({ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2} × Bool)

/-- Geometric data of a native mirror and its physical transverse chart. -/
structure NativePacketCoordinates where
  mirror : FieldMirror
  normal : Point 2
  label : CubicLabel
  transverse : P →L[ℝ] Point 2
  packetNormal : PacketNormal mirror normal
  label_reflect : ∀ x : Point 2, label.pointEquiv x = mirror.reflect x
  transverse_fixed : ∀ y : P, mirror.reflect (transverse y) = transverse y

/-- For an ordered pair of axes, the false choice corresponds to the difference
normal and the true choice to the sum normal. The transverse axes are orthonormal. -/
def nativePacketCoordinates : NativePacketAxis → NativePacketCoordinates
  | .inl i => ⟨coordinateFieldMirror i, Pi.single i 1, CubicLabel.coordinate i,
      coordinatePacketTransverse i, coordinate_packetNormal i,
      CubicLabel.coordinate_pointEquiv i, coordinatePacketTransverse_reflect i⟩
  | .inr (⟨(i, j), hij⟩, false) => ⟨diagonalFieldMirror i j hij,
      (Real.sqrt 2)⁻¹ • (Pi.single i 1 - Pi.single j 1), CubicLabel.diagonal i j,
      diagonalPacketTransverse i j hij, diagonal_packetNormal i j hij,
      CubicLabel.diagonal_pointEquiv i j hij, diagonalPacketTransverse_reflect i j hij⟩
  | .inr (⟨(i, j), hij⟩, true) => ⟨negativeDiagonalFieldMirror i j hij,
      (Real.sqrt 2)⁻¹ • (Pi.single i 1 + Pi.single j 1), CubicLabel.negativeDiagonal i j,
      negativeDiagonalPacketTransverse i j hij, negativeDiagonal_packetNormal i j hij,
      CubicLabel.negativeDiagonal_pointEquiv i j hij, negativeDiagonalPacketTransverse_reflect i j hij⟩

/-- A single delay threshold works in every native frame, with the identical compact
polynomial and ordinary cubic-orbit correlation matrix used in all frames. -/
theorem exists_native_joint_packet_matrices (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A → ∀ axis : NativePacketAxis,
      let d := nativePacketCoordinates axis
      HasJointPacketMatrixMeasure (fun t y g h =>
        spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
          ((A + t) • d.normal + d.transverse y) (d.label.orbitLabelEquiv g) h) := by
  have h (axis : NativePacketAxis) :=
    let d := nativePacketCoordinates axis
    exists_cubic_joint_packet_matrix ν p ha hw hm d.mirror d.packetNormal
      d.label d.label_reflect d.transverse d.transverse_fixed c f hf
  choose R hR hrep using h
  let A₀ := ∑ axis, R axis
  have hle (i : NativePacketAxis) : R i ≤ A₀ :=
    Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ i)
  exact ⟨A₀, (hR (.inl 0)).trans_le (hle _), fun A hA i => hrep i A ((hle i).trans hA)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
