module

public import UniqueCFT.Conformal.Modular.Bisognano.Identity
public import UniqueCFT.Analysis.Modular.Logarithm.Window
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! The spectral graph of imaginary right-wedge rapidity. Each smooth
cutoff is a bounded complex evolution on a finite frequency window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.Modular.Inclusion (StandardAt smooth)
open UniqueCFT.Modular.Bisognano (right)
open UniqueCFT.Modular (standard)

/-- Standardness is proved on the original magnetic Hilbert space. -/
abbrev Standard (R : WightmanFamily 2) := StandardAt (right R) (GNS.vacuum R)

/-- The spectral graph of exp(-αK), computed by exhausting the boost
frequencies with the canonical bounded cutoffs. On the n-th window the
multiplier at real frequency k is exp(-αk) times the cutoff. -/
def Graph (R : WightmanFamily 2) (α : ℝ) (ξ η : GNS.space R) : Prop :=
  ∃ hs : Standard R, Tendsto
    (fun n => smooth (standard hs.1 hs.2) n ((α : ℂ) * Complex.I) ξ)
    atTop (𝓝 η)

/-- A Euclidean quarter turn of the right wedge. -/
abbrev E (R : WightmanFamily 2) := Graph R (Real.pi / 2)

variable {R : WightmanFamily 2} {α : ℝ} {ξ η u v : GNS.space R}

theorem Graph.tendsto (h : Graph R α ξ η) (hs : Standard R) :
    Tendsto (fun n => smooth (standard hs.1 hs.2) n ((α : ℂ) * Complex.I) ξ)
      atTop (𝓝 η) := by
  obtain ⟨_, he⟩ := h
  exact he

theorem Graph.unique (h : Graph R α ξ η) (k : Graph R α ξ v) : η = v := by
  obtain ⟨hs, he⟩ := h
  exact tendsto_nhds_unique he (k.tendsto hs)

theorem Graph.smul (h : Graph R α ξ η) (c : ℂ) : Graph R α (c • ξ) (c • η) := by
  obtain ⟨hs, he⟩ := h
  exact ⟨hs, by simpa only [map_smul] using he.const_smul c⟩

theorem Graph.add (h : Graph R α ξ η) (k : Graph R α u v) : Graph R α (ξ + u) (η + v) := by
  obtain ⟨hs, he⟩ := h
  exact ⟨hs, by simpa only [map_add] using he.add (k.tendsto hs)⟩

end StressTensor.IsingIII.QuarterTurn
end
