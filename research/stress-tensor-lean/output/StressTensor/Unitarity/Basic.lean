module

public import UniqueCFT.Conformal.Radial.TurnAction

/-! The real primary subspace at a fixed radial energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) (d : ℝ)

def prim : Submodule ℝ (Space μ) where
  carrier := {x | Primary hμ hs d x}
  zero_mem' := by
    constructor
    · intro t _
      rw [map_zero, smul_zero]
    · intro w _ v
      rw [inner_zero_left]
  add_mem' := fun hu hv => Primary.add hμ hu hv
  smul_mem' := fun c _ hu => Primary.smul hμ hu c

@[simp] theorem mem_prim (x : Space μ) : x ∈ prim hμ hs d ↔ Primary hμ hs d x :=
  Iff.rfl

theorem prim_primary (x : prim hμ hs d) : Primary hμ hs d x.val := x.property

end StressTensor.Unitarity
end
