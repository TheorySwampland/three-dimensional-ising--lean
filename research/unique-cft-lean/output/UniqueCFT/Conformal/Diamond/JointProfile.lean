module

public import UniqueCFT.Conformal.Diamond.SampleAlgebra
public import UniqueCFT.Conformal.Diamond.LocalProfile
public import UniqueCFT.Conformal.Domain.Axes

/-! The nine modular samples can all be approximated using the same
sequence of bounded self-adjoint operators in a prescribed region.
Positive heat translates are the only vectors required in the core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Set UniqueCFT.Modular
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}
    {d : CommonDomain hR hs (fun s => (N s).action)}

/-- Heated vacuum vectors of one fixed local algebra belong to the common
domain. There is no assumed graph convergence in this condition. -/
def HeatedCore (d : CommonDomain hR hs (fun s => (N s).action)) (r : ℝ) : Prop :=
  ∀ A ∈ (N r).algebra, ∀ t ∈ Ioc (0 : ℝ) 1,
    (GNS.Spectrum.timeHeat R).T t (A (GNS.vacuum R)) ∈ d.D

theorem HeatedCore.approximates {p : Profile} {r c : ℝ} (h : HeatedCore d r)
    (hp : GNS.one R p.test ∈ localSpace (N r).algebra (GNS.vacuum R))
    (hc : 0 < c) (hL : d.L < 2*c)
    (hbox : ∀ A : ℕ → GNS.space R →L[ℂ] GNS.space R, (∀ j, A j ∈ (N r).algebra) →
      ∀ i : Fin 9, (sampleAlgebra (N c) i).RealBoxes (Domain.Axes.heatTube R) A) :
    d.Approximates p := by
  obtain ⟨A, ha, hs', ht⟩ := realOrbit_approx hp
  have hb : ∃ B : ℝ, ∀ᶠ j in atTop, ‖star (A j) (GNS.vacuum R)‖ ≤ B := by
    refine ⟨‖GNS.one R p.test‖ + 1, ?_⟩
    filter_upwards [ht.norm.eventually_le_const (lt_add_one _)] with j hj
    rwa [(hs' j).star_eq]
  have hd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ∀ᶠ j in atTop, (GNS.Spectrum.timeHeat R).T t (A j (GNS.vacuum R)) ∈ d.D :=
    Eventually.of_forall fun j => h (A j) (ha j) t ht
  obtain ⟨ξ, hv, hk⟩ := Domain.joint_modular d.D (sampleAlgebra (N c))
    (GNS.vector_smooth R time [p.test]) ht hb hd (hbox A ha)
  exact d.approximates_of_samples hc hL hv fun i => (hk i).cauchySeq

end UniqueCFT.Diamond
end
