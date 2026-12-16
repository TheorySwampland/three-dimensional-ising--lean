module

public import UniqueCFT.Conformal.Diamond.FutureRegion
public import UniqueCFT.Conformal.Modular.Limit.Interior
import UniqueCFT.Entropy.Planar.Partition.Span

/-! Compact tests exhaust the future cone directly in the graph net.
The commutant test is reduced to projections so that each test needs
only an eventual inclusion of its own support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum
open Filter UniqueCFT.Modular

variable (R : WightmanFamily 2) {ι : Type*} {l : Filter ι}

theorem core_of_compact {O : Set (Point 2)} {N : ι → VonNeumannAlgebra (GNS.space R)}
    (h : ∀ K : Set (Point 2), IsCompact K → K ⊆ O → ∀ᶠ i in l, Edge.localAlg R K ≤ N i) :
    CoreFor (eventual N l) (Edge.localAlg R O) := by
  have hle : Edge.localAlg R O ≤ (coreCommutant (eventual N l)).commutant := by
    intro X hX
    apply Entropy.Planar.Partition.commute_of_projections
    intro B hB hp
    apply (Edge.mem_localAlg R).mp hX B
    refine ⟨hp.isSelfAdjoint,fun f hf => ?_⟩
    have hb : B ∈ (Edge.localAlg R (tsupport (⇑f))).commutant :=
      VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
        mem_coreCommutant.mp hB A ((h _ hf.1 hf.2).mono fun _ hi => hi hA)
    exact Edge.graph_preserved R hb (f := f) ⟨hf.1,Set.Subset.rfl⟩
  intro Z hZ
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun X hX =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hle hX) Z (mem_coreCommutant.mpr hZ)).symm

theorem core {r : ι → ℝ} (hr : Tendsto r l atTop) :
    CoreFor (eventual (fun i => algebra R 0 (r i)) l) (Magnetic.futureAlgebra R) :=
  core_of_compact R fun _ hk hs =>
    (hr.eventually (eventually_contains hk hs)).mono fun _ hi => Edge.localAlg_mono R hi

end UniqueCFT.Diamond.Future
end
