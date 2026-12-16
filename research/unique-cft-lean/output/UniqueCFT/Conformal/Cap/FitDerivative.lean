module

public import UniqueCFT.Conformal.Cap.Fit
public import UniqueCFT.Entropy.WordAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Differentiability for the wedge and one large cap, on each
translated probe. The modular group is transported first, so the
translation does not require a separate heat-commutation lemma. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Wedge Diamond Diamond.Future Diamond.Domain
open GNS.Spectrum UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {ρ τ : ℝ} {A : GNS.space R →L[ℂ] GNS.space R}

theorem differentiable_translated {M N : VonNeumannAlgebra (GNS.space R)}
    (hi : Fits M N) (ho : Fits M N.commutant)
    (hn : StandardAt N (GNS.vacuum R)) (hτ : τ ∈ Ioc (0:ℝ) 1) (hA : A ∈ M) (v : Point 2) :
    DifferentiableAt ℝ (fun s : ℝ => boostAt (GNS.vacuum R) N (Real.exp s)
      ((GNS.translationUnitary R v)⁻¹ ((timeHeat R).T τ (A (GNS.vacuum R))))) 0 := by
  let U := GNS.translationUnitary R v
  have hu := GNS.translationUnitary_vacuum R v
  have hs := hn.transport hu rfl
  have ho' := ho.translate v
  rw [← conjugate_commutant] at ho'
  have hd := (hi.translate v).heat_mem ho' hs.1 hs.2 hA hτ
  have he := (hasDerivAt_energy _ hd).differentiableAt
  let L := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hh := L.differentiableAt.comp (0:ℝ) he
  let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
  change DifferentiableAt ℝ (fun s => U.symm (unitary (standard hs.1 hs.2) s ξ)) 0 at hh
  simp only [unitary_covariant hn.1 hn.2 rfl hu,LinearIsometryEquiv.coe_mul,
    Function.comp_apply,show GNS.translationUnitary R v = U from rfl,
    LinearIsometryEquiv.symm_apply_apply] at hh
  simp only [boostAt_eq hn,Real.log_exp]
  exact hh

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem large_domain (v : Point 2) :
    let Ω := GNS.vacuum R
    let η := (GNS.translationUnitary R v)⁻¹ ((timeHeat R).T τ (A Ω))
    let N := (completedGround hμ hR).net
    DifferentiableAt ℝ (fun s : ℝ => boostAt Ω (N.cut 0) (Real.exp s) η) 0 ∧
    DifferentiableAt ℝ (fun s : ℝ => boostAt Ω (N.cut (quad (2*ρ+1)⁻¹)) (Real.exp s) η) 0 := by
  let G := completedGround hμ hR
  let b := (2*ρ+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hq : 0 ≤ quad b := by
    intro x
    change 0 ≤ quad b x
    rw [quad_apply]
    positivity
  have hi := large_fit hμ hR hρ (lt_add_one _)
  have ho := wedge_fit_dual hμ hR ρ
  have he := G.net.cut_anti hq
  exact ⟨differentiable_translated (hi.mono le_rfl he) ho G.base hτ hA v,
    differentiable_translated hi (ho.mono le_rfl (Entropy.PulseWord.Algebra.anti he))
      (G.standardCut (Allowed.parabolic hb 0 0)) hτ hA v⟩

end UniqueCFT.Cap
end
