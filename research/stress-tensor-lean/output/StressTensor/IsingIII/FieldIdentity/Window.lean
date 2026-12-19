module

public import StressTensor.IsingIII.FieldIdentity.Component

/-! # Tensor sums on a common domain and their formal adjoints -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

/-- Complex tensor tests with all nine components in the original
spacetime coordinates. -/
abbrev ComplexWindow := Index → 𝓢(Point 2, ℂ)

def conjugateWindow (f : ComplexWindow) : ComplexWindow :=
  fun k => JointField.conjugate (f k)

def realWindow (f : Window) : ComplexWindow := fun k => coordinate k f

theorem realWindow_compact {f : Window} (hf : ∀ k, HasCompactSupport ⇑(f k)) (k : Index) :
    HasCompactSupport ⇑(realWindow f k) :=
  (hf k).comp_left (g := Complex.ofReal) Complex.ofReal_zero

/-- Form the sum before closing its graph. -/
def smearOp (J : JointField 2 (GNS.space R) Λ) (S : JointField.TensorLabel 2 Λ)
    (f : ComplexWindow) : GNS.space R →ₗ.[ℂ] GNS.space R :=
  ⟨J.domain, ∑ k : Index, J.domain.subtype.comp (J.act (S k.1 k.2) (f k))⟩

theorem smearOp_apply (f : ComplexWindow) (x : (smearOp J S f).domain) :
    smearOp J S f x = ∑ k : Index, (J.act (S k.1 k.2) (f k) x).val := by
  change (∑ k : Index, J.domain.subtype.comp (J.act (S k.1 k.2) (f k)))
    (show ↥J.domain from x) = _
  rw [LinearMap.sum_apply]
  rfl

theorem smearOp_formal (hr : J.IsRegular) (hs : ∀ i j, J.adjoint (S i j) = S i j)
    (f : ComplexWindow) :
    (smearOp J S (conjugateWindow f)).IsFormalAdjoint (smearOp J S f) := by
  intro x y
  rw [smearOp_apply, smearOp_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun k _ => letter_formal hr (hs k.1 k.2) (f k) x y

theorem smearOp_closable (hr : J.IsRegular) (hs : ∀ i j, J.adjoint (S i j) = S i j)
    (f : ComplexWindow) : (smearOp J S f).IsClosable :=
  closable_of_formal (smearOp_formal hr hs f) hr.dense

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

theorem original_realWindow (f : Window) :
    smearOp (D.joint M) stressLabel (realWindow f) = D.tensorOp M f := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  rw [smearOp_apply]
  exact D.joint_tensor M f ⟨x,hx⟩

theorem original_formal (f : ComplexWindow) :
    (smearOp (D.joint M) stressLabel (conjugateWindow f)).IsFormalAdjoint
      (smearOp (D.joint M) stressLabel f) :=
  smearOp_formal (D.joint_regular M) (fun _ _ => rfl) f

theorem original_closable (f : ComplexWindow) (c : ℂ) :
    (c • smearOp (D.joint M) stressLabel f).IsClosable :=
  closable_of_formal (formal_scale (original_formal D M f) c) (domain_dense R)

end StressTensor.IsingIII.FieldIdentity
