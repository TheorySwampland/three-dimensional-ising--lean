module

public import UniqueCFT.Conformal.Radial.Semigroup

/-! Low radial modes and a strict gain over the volume exponent in
the orthogonal remainder. The normalization of the time parameter
fixes the base of every exponential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {Δ : ℝ}

def Mode (hs : IsScaleCovariant μ Δ) (d : ℝ) (x : Space μ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → S hs t x = Real.exp (-t*d) • x

structure LowModes (hs : IsScaleCovariant μ Δ) where
  levels : Finset ℝ
  range : ∀ d ∈ levels, 0 ≤ d ∧ d ≤ 3
  part : ℝ → Space μ →L[ℝ] Space μ
  bound : ∀ d ∈ levels, ‖part d‖ ≤ 1
  mode : ∀ d ∈ levels, ∀ x, Mode hs d (part d x)
  gap : ℝ
  positive : 0 < gap
  error : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖S hs t x - ∑ d ∈ levels, Real.exp (-t*d) • part d x‖ ≤
    Real.exp (-t*(3+gap))*‖x‖

end UniqueCFT.Radial
end
