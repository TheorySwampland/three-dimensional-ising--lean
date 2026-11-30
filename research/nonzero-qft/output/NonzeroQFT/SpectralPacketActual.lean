module

public import NonzeroQFT.SpectralPacketScalar

/-! The regularity and positivity inputs for the joint spectral law of an actual cubic orbit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- Contracting a uniformly bounded finite matrix with a fixed vector gives a
uniformly bounded scalar kernel. -/
theorem exists_bound_packetMatrixQuadratic {G X : Type*} [Fintype G]
    {K : ℝ → X → G → G → ℂ} (hK : ∃ B : ℝ, ∀ t x g h, ‖K t x g h‖ ≤ B) (b : G → ℂ) :
    ∃ B : ℝ, ∀ t x, ‖packetMatrixQuadratic K b t x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK
  refine ⟨∑ g, ∑ h, ‖b g‖ * ‖b h‖ * B, fun t x => ?_⟩
  refine norm_sum_le_of_le _ fun g _ => norm_sum_le_of_le _ fun h _ => ?_
  simp only [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hB t x g h) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- A single support delay works for every polarization of a compact cubic-orbit packet.
The ordinary correlation matrix here carries the native reflection on its first index. -/
theorem exists_cubic_spatialPacket_data_from_delay (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (transverse : Y →L[ℝ] Point 2)
    (hy : ∀ y : Y, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      let K := fun t y g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h
      HasSpatialPacketPositivity K ∧ HasSpatialPacketEnergies K ∧
        (∀ b : CubicLabel → ℂ, Continuous (fun w : ℝ × Y => packetMatrixQuadratic K b w.1 w.2)) ∧
        ∀ b : CubicLabel → ℂ, ∃ B : ℝ, ∀ t x, ‖packetMatrixQuadratic K b t x‖ ≤ B := by
  obtain ⟨A₀, hA₀, h⟩ := exists_cubic_spatialPacket_from_delay ν p ha hw hm m hv r hr
    transverse.toLinearMap.toAddMonoidHom hy c f hf
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  obtain ⟨hpos, hE⟩ := h A hA
  refine ⟨hpos, hE, ?_, ?_⟩
  · intro b
    apply continuous_finsetSum
    intro g _
    apply continuous_finsetSum
    intro h _
    exact continuous_const.mul
      ((continuous_spectralPacketCorrelation_of_tangent ha hw hm c (CubicLabel.orbitFamily f)
        (r.orbitLabelEquiv g) h).comp ((continuous_const.add continuous_fst).smul continuous_const |>.add
          (transverse.continuous.comp continuous_snd)))
  · intro b
    apply exists_bound_packetMatrixQuadratic _ b
    obtain ⟨B, hB⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν p ha hw hm c (CubicLabel.orbitFamily f)
    exact ⟨B, fun t y g h => hB _ _ _⟩

/-- A single support delay works for every polarization of a compact cubic-orbit packet.
The ordinary correlation matrix here carries the native reflection on its first index. -/
theorem exists_cubic_spatialPacket_data (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (transverse : Y →L[ℝ] Point 2)
    (hy : ∀ y : Y, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      let K := fun t y g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h
      HasSpatialPacketPositivity K ∧ HasSpatialPacketEnergies K ∧
        (∀ b : CubicLabel → ℂ, Continuous (fun w : ℝ × Y => packetMatrixQuadratic K b w.1 w.2)) ∧
        ∀ b : CubicLabel → ℂ, ∃ B : ℝ, ∀ t x, ‖packetMatrixQuadratic K b t x‖ ≤ B := by
  obtain ⟨A, hA, h⟩ := exists_cubic_spatialPacket_data_from_delay ν p ha hw hm m hv r hr transverse hy c f hf
  exact ⟨A, hA, h A le_rfl⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
