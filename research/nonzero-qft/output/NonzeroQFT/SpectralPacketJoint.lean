module

public import NonzeroQFT.SpectralPacketBochner
public import NonzeroQFT.SpectralPacketProduct
public import NonzeroQFT.SpectralPacketUncompact

/-! Joint nonnegative-energy and transverse-momentum laws of the actual reflected packet. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set OsterwalderSchraderAxiom
open scoped ComplexOrder

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Spatially sampled positive energy laws produce a single joint law for every
polarization of a continuous bounded packet matrix. -/
theorem exists_packetPowerFourier_of_spatialPacket {G : Type} [Fintype G]
    {K : ℝ → P → G → G → ℂ} (hpos : HasSpatialPacketPositivity K)
    (hE : HasSpatialPacketEnergies K) (b : G → ℂ)
    (hc : Continuous fun w : ℝ × P => packetMatrixQuadratic K b w.1 w.2)
    (hB : ∃ B : ℝ, ∀ t y, ‖packetMatrixQuadratic K b t y‖ ≤ B) :
    ∃ ρ : FiniteMeasure PacketPowerMomentum, ∀ t, 0 ≤ t → ∀ y,
      packetPowerFourier ρ t y = packetMatrixQuadratic K b t y := by
  let F := packetMatrixQuadratic K b
  apply exists_packetPowerFourier_of_bernsteinMeasures F _ (hE.laplaceCombination b)
  intro N j
  have hslice (t : ℝ) : Continuous (F t) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := hB
  exact NonzeroQFT.exists_finiteMeasure_packetBochner
    (continuous_spectralPacketBernsteinWeight hslice 1 N j)
    (fun _ _ x c => (hpos.scalar b).bernsteinWeight_positive ⟨B, fun t _ => hB t⟩
      zero_le_one N j x c)

/-- In (A5), the single positive delay threshold works for every orbit polarization
and for every larger delay. For each polarization the same positive measure represents
all normal times and all transverse translations, including zero time. -/
theorem exists_cubic_joint_packet_measure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    (transverse : P →L[ℝ] Point 2) (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      let K := fun t y g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h
      ∀ b : CubicLabel → ℂ, ∃ σ : FiniteMeasure (ℝ × P),
        (∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1) ∧
        ∀ t, 0 ≤ t → ∀ y, packetEnergyFourier σ t y = packetMatrixQuadratic K b t y := by
  obtain ⟨A₀, hA₀, h⟩ := exists_cubic_spatialPacket_data_from_delay ν p ha hw hm m hv r hr transverse hy c f hf
  refine ⟨A₀, hA₀, fun A hA b => ?_⟩
  obtain ⟨hpos, hE, hc, hB⟩ := h A hA
  obtain ⟨ρ, hρ⟩ := exists_packetPowerFourier_of_spatialPacket hpos hE b (hc b) (hB b)
  have hcont : ContinuousWithinAt (fun t => packetPowerFourier ρ t 0) (Ici 0) 0 :=
    ((hc b).comp (continuous_id.prodMk continuous_const)).continuousWithinAt.congr_of_mem
      (fun t ht => hρ t ht 0) le_rfl
  exact ⟨packetEnergyMeasure ρ, ae_nonneg_packetEnergyMeasure ρ,
    fun t ht y => (packetEnergyFourier_packetEnergyMeasure ρ hcont t y).trans (hρ t ht y)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
