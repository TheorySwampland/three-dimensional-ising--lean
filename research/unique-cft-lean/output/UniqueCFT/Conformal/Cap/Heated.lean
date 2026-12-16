module

public import UniqueCFT.Conformal.Cap.FitDerivative
public import UniqueCFT.Conformal.Cap.Unitary
public import UniqueCFT.Conformal.Cap.Extension

/-! Every positive curvature is allowed for a translated physical
probe. One large cone gives differentiability of the parabolic group,
and this same group moves all the smaller cones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Wedge Diamond Diamond.Future Entropy.Sector
open GNS.Spectrum UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {ρ τ : ℝ} {A : GNS.space R →L[ℂ] GNS.space R}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem regular_cut_heated (v : Point 2) {c : ℝ} (hc : 0 < c) :
    let Ω := GNS.vacuum R
    let ξ := (timeHeat R).T τ (A Ω)
    Regular Ω ((GNS.translationUnitary R v)⁻¹ ξ) ((completedGround hμ hR).net.cut (quad c)) := by
  obtain ⟨hw,hd⟩ := large_domain hμ hR hρ hτ hA v
  exact regular_cut (completedKinematics hμ hR) (by positivity : 0 < (2*ρ+1)⁻¹) hw hd hc

theorem regular_cut_image (v : Point 2) {c : ℝ} (hc : 0 < c) :
    let Ω := GNS.vacuum R
    let ξ := (timeHeat R).T τ (A Ω)
    Regular Ω ξ (conjugate (GNS.translationUnitary R v) ((completedGround hμ hR).net.cut (quad c))) := by
  let U := GNS.translationUnitary R v
  have h := (regular_cut_heated hμ hR hρ hτ hA v hc).unitary U
    (GNS.translationUnitary_vacuum _ _)
  simpa only [U,show ∀ x, GNS.translationUnitary R v ((GNS.translationUnitary R v)⁻¹ x) = x from
    (GNS.translationUnitary R v).apply_symm_apply] using h

theorem regular_offset_heated (b : ℝ) {c : ℝ} (hc : 0 < c) :
    let Ω := GNS.vacuum R
    let ξ := (timeHeat R).T τ (A Ω)
    Regular Ω ξ ((completedGround hμ hR).net.cut (const b + quad c)) := by
  rw [← (completedKinematics hμ hR).vertical_cut]
  exact regular_cut_image hμ hR hρ hτ hA (nullFrame.symm (0,0,b)) hc

theorem admits_const_heated {c : ℝ} (hc : 0 < c) :
    Admits (completedGround hμ hR) ((timeHeat R).T τ (A (GNS.vacuum R))) (const c) := by
  have h := regular_cut_image hμ hR hρ hτ hA (displacement c) hc
  rw [constant_image hμ hR hc] at h
  exact h

end UniqueCFT.Cap
end
