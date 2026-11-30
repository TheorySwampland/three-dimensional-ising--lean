module

public import NonzeroQFT.SpectralPacketMatrixMeasure
public import NonzeroQFT.SpectralPacketUncompact

/-! A coherent matrix of joint packet measures in physical energy coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The four positive measures of each entry have nonnegative physical energy. Their
Fourier–Laplace transforms recover the kernel, and their matrix quadratic forms give positive
measures on every Borel set. -/
theorem exists_packetMatrixEnergyMeasure {G : Type*} [Fintype G]
    {K : ℝ → P → G → G → ℂ}
    (hK : ∀ b : G → ℂ, ∃ ρ : FiniteMeasure PacketPowerMomentum,
      ∀ t, 0 ≤ t → ∀ y, packetPowerFourier ρ t y = packetMatrixQuadratic K b t y)
    (hc : ∀ b : G → ℂ, ContinuousWithinAt (fun t => packetMatrixQuadratic K b t 0) (Ici 0) 0) :
    ∃ parts : G → G → Fin 4 → FiniteMeasure (ℝ × P),
      (∀ g h i, ∀ᵐ q ∂(parts g h i).toMeasure, 0 ≤ q.1) ∧
      (∀ t, 0 ≤ t → ∀ y g h,
        ∑ i, packetPolarizationCoeff i * packetEnergyFourier (parts g h i) t y = K t y g h) ∧
      ∀ b : G → ℂ, ∃ σ : FiniteMeasure (ℝ × P),
        (∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1) ∧
        (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier σ t y = packetMatrixQuadratic K b t y) ∧
        ∀ s, MeasurableSet s →
          (∑ g, ∑ h, star (b g) * b h * packetPolarizedMeasure (parts g h) s) =
            (σ.toMeasure.real s : ℂ) := by
  classical
  choose ρ hρ using hK
  have hcont (b : G → ℂ) :
      ContinuousWithinAt (fun t => packetPowerFourier (ρ b) t 0) (Ici 0) 0 :=
    (hc b).congr_of_mem (fun t ht => hρ b t ht 0) le_rfl
  have htransform (b : G → ℂ) (t : ℝ) (y : P) :
      packetEnergyFourier (packetEnergyMeasure (ρ b)) t y = packetPowerFourier (ρ b) t y :=
    packetEnergyFourier_packetEnergyMeasure (ρ b) (hcont b) t y
  have hmap : Measurable packetEnergyCoordinate := by
    unfold packetEnergyCoordinate
    fun_prop
  let parts (g h : G) (i : Fin 4) := packetEnergyMeasure (ρ (packetPolarizationVector g h i))
  refine ⟨parts, fun g h i => ae_nonneg_packetEnergyMeasure _, ?_, fun b => ?_⟩
  · intro t ht y g h
    simp only [parts, htransform]
    exact packetMatrixMeasure_transform ρ hρ t ht y g h
  · refine ⟨packetEnergyMeasure (ρ b), ae_nonneg_packetEnergyMeasure _,
      fun t ht y => (htransform b t y).trans (hρ b t ht y), ?_⟩
    intro s hs
    have hreal (ν : FiniteMeasure PacketPowerMomentum) :
        (packetEnergyMeasure ν).toMeasure.real s =
          ν.toMeasure.real (packetEnergyCoordinate ⁻¹' s) := by
      simp only [measureReal_def, packetEnergyMeasure, FiniteMeasure.toMeasure_map,
        Measure.map_apply hmap hs]
    have hcoherent := packetMatrixMeasure_coherent ρ hρ b (hmap hs)
    simpa only [parts, packetPolarizedMeasure_apply _ hs,
      packetPolarizedMeasure_apply _ (hmap hs), hreal] using hcoherent

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
