module

public import NonzeroQFT.SpectralPacketJoint
public import NonzeroQFT.SpectralPacketMatrixEnergy

/-! The positive matrix measure representing the actual native reflected orbit in (A5). -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- A joint finite matrix measure on nonnegative energy and transverse momentum.
The four parts represent each complex entry by polarization. Every Borel set yields
a positive semidefinite matrix, with the same scalar law representing its quadratic
form at every set and at every Fourier–Laplace test. -/
def HasJointPacketMatrixMeasure {G : Type*} [Fintype G] (K : ℝ → P → G → G → ℂ) : Prop :=
  ∃ parts : G → G → Fin 4 → FiniteMeasure (ℝ × P),
    (∀ g h i, ∀ᵐ q ∂(parts g h i).toMeasure, 0 ≤ q.1) ∧
    (∀ t, 0 ≤ t → ∀ y g h,
      ∑ i, packetPolarizationCoeff i * packetEnergyFourier (parts g h i) t y = K t y g h) ∧
    ∀ b : G → ℂ, ∃ σ : FiniteMeasure (ℝ × P),
      (∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1) ∧
      (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier σ t y = packetMatrixQuadratic K b t y) ∧
      ∀ s, MeasurableSet s →
        (∑ g, ∑ h, star (b g) * b h * packetPolarizedMeasure (parts g h) s) =
          (σ.toMeasure.real s : ℂ)

/-- Formula (A5) for a compact polynomial of the actual tangent at a native
reflection. The permutation of the cubic orbit occurs on the left of the matrix. -/
theorem exists_cubic_joint_packet_matrix (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    (transverse : P →L[ℝ] Point 2) (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      HasJointPacketMatrixMeasure (fun t y g h =>
        spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
          ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h) := by
  obtain ⟨A₀, hA₀, h⟩ := exists_cubic_spatialPacket_data_from_delay ν p ha hw hm m hv r hr transverse hy c f hf
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  obtain ⟨hpos, hE, hc, hB⟩ := h A hA
  exact exists_packetMatrixEnergyMeasure
    (fun b => exists_packetPowerFourier_of_spatialPacket hpos hE b (hc b) (hB b))
    (fun b => ((hc b).comp (continuous_id.prodMk continuous_const)).continuousWithinAt)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
