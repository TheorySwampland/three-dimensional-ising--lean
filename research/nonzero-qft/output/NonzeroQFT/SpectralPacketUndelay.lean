module

public import NonzeroQFT.SpectralPacketIdentity
public import NonzeroQFT.SpectralPacketHalfSpace
public import NonzeroQFT.SpectralPacketTimeWeight

/-! Delaying an actual positive-half-space polynomial preserves its joint spectral support. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The spectral support of the original polynomial is the support of any positive
joint law representing its delayed identity-label quadratic form in (A5).
No lower bound on the delay beyond nonnegativity enters the comparison. -/
theorem exists_halfSpace_packet_same_support (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    (transverse : P →L[ℝ] Point 2) (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    ∃ σ : FiniteMeasure (ℝ × P),
      (∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1) ∧
      (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier σ t y =
        mirrorPolynomialPair μ c (fun i j => shiftProbe (t • v + transverse y) (f i j))
          (fun i j => m.reflectTest (f i j))) ∧
      ∀ (A : ℝ), 0 ≤ A → ∀ τ : FiniteMeasure (ℝ × P),
        (∀ᵐ q ∂τ.toMeasure, 0 ≤ q.1) →
        (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier τ t y =
          packetMatrixQuadratic (fun u z g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
            ((A + u) • v + transverse z) (r.orbitLabelEquiv g) h) (Pi.single CubicLabel.identity 1) t y) →
        σ.toMeasure.support = τ.toMeasure.support := by
  obtain ⟨σ, hσ, h⟩ := exists_halfSpace_joint_packet_measure ν p ha hw hm m hv transverse hy c f hf
  refine ⟨σ, hσ, h, fun A hA τ hτ hdel => ?_⟩
  apply support_eq_of_packetEnergyFourier_delay hA hσ hτ
  intro t ht y
  rw [h _ (add_nonneg ht hA), hdel _ ht, packetMatrixQuadratic_single, cubicPacket_identity_pair μ m r hr]
  rw [add_comm t A]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
