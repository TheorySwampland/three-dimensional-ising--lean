module

public import UniqueCFT.Conformal.Domain.FutureModular
public import UniqueCFT.Conformal.Magnetic.HeatDerivative
public import UniqueCFT.Conformal.Magnetic.HeatPreserves
public import UniqueCFT.Conformal.Magnetic.Scale
public import UniqueCFT.Conformal.Magnetic.WordScale

/-! The future cone modular group fixes the physical field law up to
a single field dimension as soon as the heated point lies in the
limiting graph with a common scalar counterterm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open Diamond.Domain.Magnetic.Plane (Profile heatPoint heatPoint_derivative heatPoint_ne_zero)
open Diamond.Future (coneGroup)
open Diamond.Domain (energy)
open scoped Topology

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)
    (hc : Modular.Cyclic (futureAlgebra R).commutant (GNS.vacuum R))

theorem scale_of_cone_heat {Δ : ℝ}
    (ho : ∀ r : ℝ, 0 < r → ∀ s : ℝ, (coneGroup hR hc).U s (heatPoint P hμ hK hR r) =
      Real.exp (s*Δ) • heatPoint P hμ hK hR (Real.exp s*r)) :
    IsScaleCovariant μ Δ :=
  scale_of_words hμ hK hR (heat_scale_preserves P hμ hK hR le_rfl hc
    (coneMotion_translation hR hc) (coneMotion_vacuum hR hc) (coneMotion_conjugate hR hc) ho)

theorem scale_of_cone_approximation {ι : Type*} {l : Filter ι} [l.NeBot] {b : ι → ℝ}
    (hu : ∀ r : ℝ, 0 < r → Approximation (coneGroup hR hc) l b
      (heatPoint P hμ hK hR r) (r • (-energy (GNS.timeGroup R Diamond.time) (heatPoint P hμ hK hR r)))) :
    ∃ Δ : ℝ, Tendsto b l (𝓝 Δ) ∧ IsScaleCovariant μ Δ := by
  obtain ⟨Δ, hd, ho⟩ := exists_common_dimension (fun _ => heatPoint_derivative P hμ hK hR)
    hu (heatPoint_ne_zero P hμ hK hR zero_lt_one) zero_lt_one
  exact ⟨Δ, hd, scale_of_cone_heat P hμ hK hR hc ho⟩

end UniqueCFT.Magnetic
end
