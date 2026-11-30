module

public import NonzeroQFT.SpectralPacketActual
public import NonzeroQFT.SpectralPacketBernsteinLimit
public import NonzeroQFT.SpectralPacketGrid
public import NonzeroQFT.SpectralPacketCompactness

/-! Assembly of a positive joint energy–momentum law from the transverse Bernstein weights. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped ComplexOrder Topology NNReal

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The spatial Bochner laws of the Bernstein weights give a single joint law on
the time multiplier and transverse momentum. Its momenta have a fixed marginal
throughout the grid approximation. -/
theorem exists_packetPowerFourier_of_bernsteinMeasures
    (F : ℝ → P → ℂ)
    (hW : ∀ N (j : Fin (N + 1)), ∃ ξ : FiniteMeasure P,
      ∀ y, charFun ξ.toMeasure y = spectralPacketBernsteinWeight F 1 N j y)
    (hL : ∀ y, ∃ (ρ : Fin 4 → FiniteMeasure ℝ≥0) (c : Fin 4 → ℂ), ∀ t : ℝ, 0 ≤ t →
      F t y = ∑ i, c i * ((∫ E : ℝ≥0, Real.exp (-t * E) ∂(ρ i).toMeasure : ℝ) : ℂ)) :
    ∃ ρ : FiniteMeasure PacketPowerMomentum, ∀ t, 0 ≤ t → ∀ y, packetPowerFourier ρ t y = F t y := by
  choose ξ hξ using hW
  let σ (N : ℕ) := NonzeroQFT.spectralPacketGridMeasure (ξ N)
  let η := (σ 0).map Prod.snd
  have hsum (N : ℕ) (y : P) : (∑ j, charFun (ξ N j).toMeasure y) = F 0 y := by
    simp_rw [hξ]
    obtain ⟨ρ, c, hρ⟩ := hL y
    exact sum_spectralPacketBernsteinWeight_of_laplaceCombination ρ c hρ N
  have hmarg (N : ℕ) : (σ N).map Prod.snd = η := by
    apply NonzeroQFT.spectralPacketGridMeasure_map_snd_eq
    intro y
    exact (hsum N y).trans ((hsum 0 y).symm.trans
      (NonzeroQFT.charFun_spectralPacketGridMeasure_map_snd (ξ 0) y).symm)
  have htrans (t : ℝ) (ht : 0 ≤ t) (y : P) (N : ℕ) :
      packetPowerFourier (σ N) t y = spectralPacketBernsteinSum F t N y := by
    have hm : Measurable (fun x : Set.Icc (0 : ℝ) 1 => (((x : ℝ) ^ t : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht).comp continuous_subtypeVal)).measurable
    simpa only [σ, packetPowerFourier, mul_comm Complex.I, hξ, spectralPacketBernsteinSum] using
      NonzeroQFT.integral_spectralPacketGridMeasure (ξ N) _ hm y
  obtain ⟨ρ, _, hρ⟩ := exists_joint_packet_measure σ η hmarg F (fun t ht y => by
    simp_rw [htrans t ht y]
    obtain ⟨ρ, c, hρ⟩ := hL y
    exact tendsto_spectralPacketBernsteinSum_of_laplaceCombination ρ c hρ ht)
  exact ⟨ρ, hρ⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
