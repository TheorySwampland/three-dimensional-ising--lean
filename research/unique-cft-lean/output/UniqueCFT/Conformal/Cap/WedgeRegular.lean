module

public import UniqueCFT.Conformal.Cap.WedgeInner
public import UniqueCFT.Conformal.Sector.Limit
public import UniqueCFT.Analysis.Modular.Logarithm.Domain
import Mathlib.Tactic.Linarith

/-! Local uniform bounds on a moving family of modular readings.
The inner and outer comparison use independently translated diamonds,
each with a fixed margin for localization of the probe algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector Diamond Diamond.Future Diamond.Domain GNS.Spectrum
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Entropy.Sector Filter Set
open scoped Topology Real

variable {R : WightmanFamily 2} {ρ τ : ℝ}
    {M N : VonNeumannAlgebra (GNS.space R)} {A : GNS.space R →L[ℂ] GNS.space R}

theorem regular_fits (hd : Fits M N) (hc : Fits M N.commutant)
    (hs : StandardAt N (GNS.vacuum R)) (hτ : τ ∈ Ioc (0:ℝ) 1) (hA : A ∈ M) :
    Regular (GNS.vacuum R) ((timeHeat R).T τ (A (GNS.vacuum R))) N := by
  refine ⟨hs,?_⟩
  have hm := hd.heat_mem hc hs.1 hs.2 hA hτ
  exact integrable_gap_of_derivative (S := standard hs.1 hs.2) (hasDerivAt_energy _ hm)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem displaced_regular (z : Point 2) :
    let Ω := GNS.vacuum R
    let ξ := (timeHeat R).T τ (A Ω)
    Regular Ω ξ (displaced hμ hR (ρ+1) z) ∧
      Regular Ω ξ (displaced hμ hR (ρ+1) z).commutant := by
  have hl : 2*ρ < 2*(ρ+1) := by linarith
  have hd := (completed_fits hμ hR (-(ρ+1)) hl).translate z
  have hc := (completed_fits_dual hμ hR (-(ρ+1)) (2*(ρ+1)) ρ).translate z
  rw [← Wedge.conjugate_commutant] at hc
  have hs := (completed_standardAt hμ hR (-(ρ+1)) (by linarith : 0 < 2*(ρ+1))).transport
    (GNS.translationUnitary_vacuum R z) rfl
  refine ⟨regular_fits hd hc hs hτ hA,regular_fits hc ?_ ⟨hs.2,?_⟩ hτ hA⟩
  · rwa [VonNeumannAlgebra.commutant_commutant]
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact hs.1

theorem wedge_bounds (s b θ : ℝ) :
    let Ω := GNS.vacuum R
    let ξ := (timeHeat R).T τ (A Ω)
    ∃ P Q : VonNeumannAlgebra (GNS.space R), Regular Ω ξ P ∧ Regular Ω ξ Q ∧
      (∀ᶠ φ in 𝓝 θ, P ≤ face hμ hR s b φ) ∧ (∀ᶠ φ in 𝓝 θ, face hμ hR s b φ ≤ Q) := by
  obtain ⟨z,hz⟩ := wedge_lower hμ hR s b θ (ρ+1)
  obtain ⟨w,hw⟩ := wedge_upper hμ hR s b θ (ρ+1)
  exact ⟨_,_,(displaced_regular hμ hR hρ hτ hA z).1,
    (displaced_regular hμ hR hρ hτ hA w).2,hz,hw⟩

theorem wedge_regular (s b θ : ℝ) :
    Regular (GNS.vacuum R) ((timeHeat R).T τ (A (GNS.vacuum R))) (face hμ hR s b θ) := by
  obtain ⟨_,_,hh,hk,hl,hu⟩ := wedge_bounds hμ hR hρ hτ hA s b θ
  exact hh.between hk hl.self_of_nhds hu.self_of_nhds

end UniqueCFT.Cap
end
