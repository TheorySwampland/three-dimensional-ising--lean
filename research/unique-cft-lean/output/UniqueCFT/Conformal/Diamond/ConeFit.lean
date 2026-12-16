module

public import UniqueCFT.Conformal.Diamond.Future
public import UniqueCFT.Conformal.Domain.FitEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A fixed small diamond can be moved into any longer diamond and
into its spacelike complement, in each case with an open set of
translation parameters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular Domain GNS.Spectrum Filter
open scoped Topology

variable {R : WightmanFamily 2} {ρ a : ℝ}

/-- The open set of admissible displacements is a diamond of residual
length. No translation covariance of the modular generators is used. -/
theorem fits (R : WightmanFamily 2) (T : ℝ) (ha : 2*ρ < a) :
    Fits (algebra R (-ρ) (2*ρ)) (algebra R T a) := by
  obtain ⟨u,hu⟩ := nonempty (T+ρ) (sub_pos.mpr ha)
  refine ⟨u, ?_⟩
  filter_upwards [(isOpen_region _ _).mem_nhds hu] with y hy
  unfold algebra
  rw [Edge.localAlg_translation]
  apply Edge.localAlg_mono
  rintro _ ⟨x,hx,rfl⟩
  constructor
  · have h := add_closed hx.1 (show y - (T+ρ) • time ∈ closedFutureCone 2 from
      ⟨hy.1.1.le,hy.1.2.le⟩)
    rwa [show x - (-ρ) • time + (y - (T+ρ) • time) = x + y - T • time by module] at h
  · have h := add_closed hx.2 (show (T+ρ+(a-2*ρ)) • time - y ∈ closedFutureCone 2 from
      ⟨hy.2.1.le,hy.2.2.le⟩)
    rwa [show ((-ρ)+2*ρ) • time - x + ((T+ρ+(a-2*ρ)) • time - y) =
      (T+a) • time - (x+y) by module] at h

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

include hμ hR

/-- A translated wedge gives a common spacelike location. -/
theorem fits_dual (T a ρ : ℝ) :
    Fits (algebra R (-ρ) (2*ρ)) (algebra R T a).commutant := by
  have hs : Entropy.PulseWord.Algebra.Apart (algebra R T a) (Edge.localAlg R (beside T a)) :=
    Edge.strong_locality (Wick.regularFields hμ hR) fun _ hf _ hg _ hx _ hy =>
      separated (hf.2 hx) (hg.2 hy)
  obtain ⟨u,hu⟩ := beside_nonempty (T-ρ) (a+2*ρ)
  refine ⟨u, ?_⟩
  filter_upwards [(isOpen_beside _ _).mem_nhds hu] with y hy
  apply le_trans _ hs.symm
  unfold algebra
  rw [Edge.localAlg_translation]
  apply Edge.localAlg_mono
  rintro _ ⟨x,hx,rfl⟩
  have h₁ := first_lt hx.1
  have h₂ := first_lt hx.2
  simp [time] at h₁ h₂
  change -T < (x 1+y 1) - (x 0+y 0) ∧ T+a < (x 1+y 1) + (x 0+y 0)
  constructor <;> linarith only [hy.1,hy.2,(abs_lt.mp h₁).1,(abs_lt.mp h₂).1]

end UniqueCFT.Diamond.Future
end
