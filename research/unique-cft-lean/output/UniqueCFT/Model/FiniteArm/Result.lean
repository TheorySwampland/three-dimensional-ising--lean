module

public import UniqueCFT.Model.FiniteArm.Lattice

/-! Uniform finite-arm estimates before identifying an equality state.
For the bounded lattice sequence, the fixed positive lengths provide
the cap estimates as well as the variation along the three short cuts.
All radii, fees and pulse experiments refer to its own reconstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Entropy Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {α p γ B : ℝ}

/-- The marked changes on a physical reconstruction are needed only
after establishing the qualitative aperture estimates on that net. -/
def PhysicalStages (ν : CriticalState) (φ : NormalizationTest) : Prop :=
  ∀ (mesh : ℕ → ℝ) (μ : FieldLaw) (R : WightmanFamily 2)
    (hμ : IsSubsequentialScalingLimit ν φ mesh μ) (hR : IsWightmanReconstruction μ R),
    let N := (completedGround hμ hR).net
    IsolatedCost (GNS.vacuum R) (planeNet N) → ThinRange (GNS.vacuum R) (planeNet N) →
      ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
        StageRows (completedKinematics hμ hR) (GNS.vacuum_information R) r

theorem PolygonMean.of_stages (φ : NormalizationTest) (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (ha : α < 1/2) (hγ : 2*α < 1-γ) (hB : 0 ≤ B)
    (hs : PhysicalStages ν φ) :
    UniformTangents ν φ α p physicalStrip := by
  obtain ⟨C,hc⟩ := Isolated.exists_strip_constant ν
  obtain ⟨N,hN⟩ := guard_index
  intro D hD
  refine ⟨pulseCosts,8,trialBound α γ B D C,N,by norm_num,
    trialBound_nonneg hγ ha hB hD.le hc.1,?_⟩
  intro t μ ht hμ hb
  obtain ⟨_,R,hR⟩ := tangent_quantum_field (ν := ν) hμ
  exact ⟨_,_,h.tangent_of_stages hα ha hγ hB hD.le hc hN hμ hR.reconstruction ht hb
    (hs _ μ R hμ hR.reconstruction)⟩

end UniqueCFT.Selection.FiniteArm
end
