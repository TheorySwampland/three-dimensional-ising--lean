module

public import UniqueCFT.Conformal.Transfer.RealityPlane
public import UniqueCFT.Conformal.Transfer.HeatProxy

/-! Ordinary conjugation of plane readings commutes with imaginary-time
evolution. Both sides can be tested against the same plane by the
Euclidean time-shift formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy.Planar Coupling
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick
open scoped InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

def reverseVector (x : GNS.space R) : GNS.space R :=
  (identification hμ hR).symm ((planeConjugation μ).act (identification hμ hR x))

theorem identify_reverse (x : GNS.space R) :
    identification hμ hR (reverseVector hμ hR x) =
      (planeConjugation μ).act (identification hμ hR x) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem reverse_twice (x : GNS.space R) :
    reverseVector hμ hR (reverseVector hμ hR x) = x := by
  apply (identification hμ hR).injective
  rw [identify_reverse,identify_reverse,Entropy.PulseWord.Algebra.Conjugation.twice]

theorem reverse_inner (x y : GNS.space R) :
    ⟪reverseVector hμ hR x,reverseVector hμ hR y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [← (identification hμ hR).inner_map_map, identify_reverse, identify_reverse,
    Entropy.PulseWord.Algebra.Conjugation.inner_eq,LinearIsometryEquiv.inner_map_map]

theorem receiving_reverse (t : ℝ) (x : GNS.space R) :
    receiving hμ hR t (reverseVector hμ hR x) =ᵐ[μ.toMeasure]
      fun ω => conj (receiving hμ hR t x ω) := by
  have hp := shift_preserving hμ (timeShiftVec 2 t)
  rw [receiving,identify_reverse]
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (planeConjugation_ae (identification hμ hR x))).trans ?_)
  exact (Lp.coeFn_compMeasurePreserving (identification hμ hR x).val hp).symm.mono
    fun _ h => congrArg conj h

theorem reverse_heat_pair {t : ℝ} (ht : 0 ≤ t) (x y : GNS.space R) :
    ⟪reverseVector hμ hR y,(timeHeat R).T t (reverseVector hμ hR x)⟫_ℂ =
      ⟪x,(timeHeat R).T t y⟫_ℂ := by
  rw [heat_pair hμ hR ht, identify_reverse, inner_heat hμ hR ht,
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeConjugation_ae (identification hμ hR y), receiving_reverse hμ hR t x]
    with ω h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply,RCLike.inner_apply,starRingEnd_self_apply,mul_comm]

theorem reverse_heat {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    reverseVector hμ hR ((timeHeat R).T t x) = (timeHeat R).T t (reverseVector hμ hR x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y,rfl⟩ := (Function.Involutive.surjective (reverse_twice hμ hR)) y
  rw [reverse_inner,reverse_heat_pair hμ hR ht]
  exact heat_inner (positiveSpectrum R Diamond.time time_future) ht x y

theorem planeConjugation_heat {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    (planeConjugation μ).act (identification hμ hR ((timeHeat R).T t x)) =
      identification hμ hR ((timeHeat R).T t (reverseVector hμ hR x)) := by
  rw [← identify_reverse, reverse_heat hμ hR ht]

end UniqueCFT.StripWindow.Interior
end
