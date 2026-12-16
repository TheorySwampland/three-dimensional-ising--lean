module

public import UniqueCFT.Conformal.Cap.WedgeEnergy
import Mathlib.Tactic.Linarith

/-! The two null generators in the translated wedge formula are the
physical generators on the common energy domain. Only scalar modular
readings at the indicated wedges are needed in the calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Cone GNS.Spectrum Diamond.Future Diamond.Domain Entropy.Sector MeasureTheory Set
open scoped InnerProductSpace Real

variable {R : WightmanFamily 2} {ξ : GNS.space R}

theorem ray_means (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) :
    let e := (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2
    (Integrable (rayEnergy ξ) turn ∧ mean (rayEnergy ξ) = e) ∧
      (Integrable (fun θ => rayEnergy ξ (θ+π)) turn ∧ mean (fun θ => rayEnergy ξ (θ+π)) = e) := by
  exact ⟨by simpa only [add_zero] using ray_energy_mean hx 0,ray_energy_mean hx π⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem wedge_affine (hr : ∀ s b θ, Regular (GNS.vacuum R) ξ (face hμ hR s b θ))
    (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) (s b θ : ℝ) :
    wedgeValue hμ hR ξ s b θ = wedgeValue hμ hR ξ 0 0 θ +
      s * rayEnergy ξ (θ+π) - b * rayEnergy ξ θ := by
  have hd (c : ℝ) : wedgeValue hμ hR ξ c 0 θ + wedgeValue hμ hR ξ 0 c (θ+π) = 0 := by
    unfold wedgeValue
    rw [← wedge_duality]
    exact value_complement (hr _ _ _) (by rw [wedge_duality]; exact hr _ _ _)
  have he (s b φ : ℝ) : wedgeValue hμ hR ξ s b φ - wedgeValue hμ hR ξ s s φ =
      (s-b) * rayEnergy ξ φ := wedge_delta hμ hR (hr _ _ _) (hr _ _ _)
        (spacetime_control R (ray φ) hx).1
  linarith only [hd s,hd 0,he s b θ,he s 0 θ,he 0 s (θ+π)]

variable {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem probe_affine (s b θ : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    wedgeValue hμ hR ξ s b θ = wedgeValue hμ hR ξ 0 0 θ +
      s * rayEnergy ξ (θ+π) - b * rayEnergy ξ θ :=
  wedge_affine hμ hR (wedge_regular hμ hR hρ hτ hA)
    (timeHeat_mem R Diamond.time hτ.1 _) s b θ

theorem boost_mean_zero :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Integrable (wedgeValue hμ hR ξ 0 0) turn ∧ mean (wedgeValue hμ hR ξ 0 0) = 0 := by
  simpa only [sub_self,mul_zero] using wedge_mean hμ hR hρ hτ hA 0 0

end UniqueCFT.Cap
end
