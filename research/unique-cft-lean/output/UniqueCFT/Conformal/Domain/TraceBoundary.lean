module

public import UniqueCFT.Conformal.Domain.TraceEstimate
public import UniqueCFT.Conformal.Domain.PlaneBoundary
public import UniqueCFT.Conformal.Spectrum.Regular

/-! The canonical sharp reading gives a regular field on the actual
Wightman Hilbert space. Locality follows directly from invariance
of the closed Wightman word graphs under the commutant. It does not
require an independent identification of all bounded plane operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set Coupling QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {R : WightmanFamily 2} {N : ℝ → LocalAlgebra (GNS.vacuum R)}
    {f : RealTest} {O : Set (Point 2)}

/-- Each compactly supported field occurs in every sufficiently
large region of the net. -/
def Exhausts (N : ℝ → LocalAlgebra (GNS.vacuum R)) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∀ᶠ r in atTop, ∃ O : Set (Point 2), Edge.Supported O f ∧ Edge.localAlg R O ≤ (N r).algebra

theorem weak_local {A : GNS.space R → GNS.space R}
    (F : Seed (positiveSpectrum R time time_future) A)
    (hc : SmallCommutator (timeHeat R) A) (hm : Matches R f A)
    {M : VonNeumannAlgebra (GNS.space R)}
    (hf : Edge.Supported O f) (hM : Edge.localAlg R O ≤ M) :
    WeakCommutation (timeHeat R) A M := by
  let T : TestField (timeHeat R) f (extension (timeHeat R) A) := ⟨F.closed hc,hm⟩
  have hg (x : GNS.space R) (hx : x ∈ core (timeHeat R)) :
      Double.pair x (A x) ∈ Edge.graph R f := by
    have he := (extension_core (positiveSpectrum R time time_future) F.symmetric hx).2
    rw [← he]
    exact Edge.field_core T (Edge.hot_mem hx)
  intro X hX x hx y hy
  have hm' : X ∈ (Edge.localAlg R O).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY =>
      VonNeumannAlgebra.mem_commutant_iff.mp hX _ (hM hY)
  exact Edge.graph_symmetric (hg x hx) (Edge.graph_preserved R hm' hf _ (hg y hy))

namespace Profile.Regular

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {hμ : IsSubsequentialScalingLimit ν q a μ} {P : Profile}
    (D : Regular P hμ) (hR : IsWightmanReconstruction μ R)

/-- Sharp spatial fields in the GNS representation, before smearing
in the physical time variable. -/
def letters := D.reading.field (Wick.identification hμ hR)

def spatial : Spatial (positiveSpectrum R time time_future) (D.letters hR) :=
  (D.estimate hR).spatial (Wick.transfer hμ hR)

theorem matches_test (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Matches R f (integrated R (D.letters hR) f) := by
  intro u v
  have h := Wick.boundary hμ hR (D.estimate hR) D.trace f hf u v
  exact h.congr fun n => ((D.estimate hR).integrated_matrix (Wick.transfer hμ hR)
    hf (HeatField.scale_mem n) (GNS.vector R u) (GNS.vector R v)).symm

include D hR in
theorem regularFields (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Nonempty (Edge.Regular R f) :=
  Edge.regular_of_spatial (D.spatial hR) (D.matches_test hR) hf

include D hR in
theorem essentialFields : Edge.EssentialFields R := by
  intro f hf
  obtain ⟨F⟩ := D.regularFields hR f hf
  exact F.essential

/-- The original compact fields, with their closed realizations on
the energy domain. -/
def field := realize R (integrated R (D.letters hR))

theorem magneticInput (hn : Exhausts N) : MagneticInput (timeHeat R) (D.field hR) N := by
  apply Magnetic.magneticInput
  intro f hf
  let F := Classical.choice ((D.spatial hR).exists_slice hf)
  let G := Classical.choice ((D.spatial hR).exists_slice (derivativeTest_compact hf))
  let H := F.motion G ((D.spatial hR).derivative hf)
  have hm := D.matches_test hR f hf
  refine ⟨F.seed,H,?_,hm⟩
  filter_upwards [hn f hf] with r hr
  obtain ⟨O,ho,hr⟩ := hr
  exact weak_local F.seed (F.seed.small H) hm ho hr

end Profile.Regular
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
