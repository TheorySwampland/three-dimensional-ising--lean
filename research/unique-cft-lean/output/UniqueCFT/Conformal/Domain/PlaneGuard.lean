module

public import UniqueCFT.Conformal.Domain.TraceActual
public import UniqueCFT.Conformal.Spectrum.Locality

/-! Passing a bounded commutation relation for all translated plane
truncations to the magnetic graph net. The bounded operators need
not preserve the positive heat range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum Coupling
open scoped InnerProductSpace

attribute [local instance] Wick.plane_le

variable {R : WightmanFamily 2} {f : RealTest}
    {A : GNS.space R → GNS.space R} {N : VonNeumannAlgebra (GNS.space R)}

theorem weak_of_hot (F : Seed (positiveSpectrum R time time_future) A)
    (hC : SmallCommutator (timeHeat R) A) (hm : Matches R f A)
    (hw : WeakCommutation (timeHeat R) A N) {B : GNS.space R →L[ℂ] GNS.space R}
    (hB : B ∈ N.commutant) : Edge.Weak R f B := by
  let T : TestField (timeHeat R) f (extension (timeHeat R) A) := ⟨F.closed hC,hm⟩
  have hv (u : List RealTest) :
      (GNS.vector R u,GNS.vector R (f :: u)) ∈ closure (graph (timeHeat R) A) := by
    have he : closure (graph (timeHeat R) A) = adjoint (timeHeat R) A :=
      close_adjoint (positiveSpectrum R time time_future) F.symmetric hC
    rw [he,← T.acts]
    exact extension_mem (T.domain_mem (GNS.vector_mem_generatorDomain R time u))
  intro u v
  have he : ⟪GNS.vector R u,B (GNS.vector R (f :: v))⟫_ℂ =
      ⟪GNS.vector R (f :: u),B (GNS.vector R v)⟫_ℂ :=
    symmetric_pair (hv u) (stable hw hB (hv v))
  exact (inner_conj_symm ..).symm.trans
    ((congrArg (starRingEnd ℂ) he.symm).trans (inner_conj_symm ..))

namespace Profile.Regular

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {P : Profile}
    (D : Regular P hμ) (hR : IsWightmanReconstruction μ R)

theorem weak_of_translated (hf : HasCompactSupport (⇑f))
    (ht : D.reading.TranslatedIn (Wick.identification hμ hR) (Edge.clock R) f N)
    {B : GNS.space R →L[ℂ] GNS.space R} (hB : B ∈ N.commutant) : Edge.Weak R f B := by
  let F := Classical.choice ((D.spatial hR).exists_slice hf)
  let G := Classical.choice ((D.spatial hR).exists_slice (derivativeTest_compact hf))
  have hw := F.weakCommutation ((D.estimate hR).localSlices (Wick.transfer hμ hR) hf ht)
  exact weak_of_hot F.seed (F.seed.small (F.motion G ((D.spatial hR).derivative hf)))
    (D.matches_test hR f hf) hw hB

theorem localAlg_of_translated {O : Set (Point 2)}
    (h : ∀ f, Edge.Supported O f →
      D.reading.TranslatedIn (Wick.identification hμ hR) (Edge.clock R) f N) :
    Edge.localAlg R O ≤ N :=
  Edge.localAlg_le (D.essentialFields hR) fun _ hB f hf =>
    D.weak_of_translated hR hf.1 (h f hf) hB

end Profile.Regular
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
