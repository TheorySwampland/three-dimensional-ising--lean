module

public import UniqueCFT.Conformal.Cap.Shift
public import UniqueCFT.Conformal.Cap.ReflectionHeat

/-! Both endpoint probes are heated local vectors. Their localization
radius may grow with the endpoint, but the heating time is unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Diamond.Future Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA in
theorem past_represents (T : ℝ) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ∃ A' ∈ completed hμ hR (-ρ') (2*ρ'),
      pastVector R T ((timeHeat R).T τ (A (GNS.vacuum R))) =
        (timeHeat R).T τ (A' (GNS.vacuum R)) := by
  obtain ⟨r,hr,B,hB,he⟩ := shift_represents hμ hR hρ hτ hA T
  have hb := (wedgeConjugation R).push_mem_image hB
  rw [mirror_centered hμ hR] at hb
  refine ⟨r,hr,_,hb,?_⟩
  rw [pastVector,he,reflection_heat R hτ.1.le,(wedgeConjugation R).push_apply]
  rw [show (wedgeConjugation R).act (GNS.vacuum R) = GNS.vacuum R from reflectionMap_vacuum R]

end UniqueCFT.Cap
end
