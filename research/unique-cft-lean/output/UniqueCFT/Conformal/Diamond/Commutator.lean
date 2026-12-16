module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Weak differentiation of a conjugated unbounded field. The field
need not preserve the domain of the group generator. Only a single
mixed orbit requires strong continuity, with no derivative there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A vanishing first factor makes continuity of the other sufficient. -/
theorem inner_derivative_of_zero {u v : ℝ → E} {u' : E}
    (hu : HasDerivAt u u' 0) (hu₀ : u 0 = 0) (hv : ContinuousAt v 0) :
    HasDerivAt (fun t => ⟪u t, v t⟫_ℂ) ⟪u', v 0⟫_ℂ 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht := hu.tendsto_slope_zero.inner (𝕜 := ℂ)
    (hv.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  simpa only [zero_add, hu₀, sub_zero, inner_zero_left, inner_smul_left_eq_smul] using ht

/-- Differentiate the weak orbit. The symmetry identity is used only
with the first argument frozen at zero. -/
theorem weak_orbit_derivative {u v w : ℝ → E} {u' v' a : E}
    (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) (hw : ContinuousAt w 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪u 0, w t⟫_ℂ = ⟪a, v t⟫_ℂ) :
    HasDerivAt (fun t => ⟪u t, w t⟫_ℂ) (⟪u', w 0⟫_ℂ + ⟪a, v'⟫_ℂ) 0 := by
  have h₁ := inner_derivative_of_zero (hu.sub_const (u 0)) (sub_self _) hw
  have h₂ := (hasDerivAt_const (0 : ℝ) a).inner ℂ hv
  rw [inner_zero_left, add_zero] at h₂
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [hs] with t ht
  rw [Pi.add_apply, inner_sub_left, ht, sub_add_cancel]

/-- Here J denotes the skew generator iK. The field and the varied
field are evaluated only on the displayed vectors. -/
def WeakBracket (J A B : E → E) (η ξ : E) : Prop :=
  ⟪η, B ξ⟫_ℂ = -⟪J η, A ξ⟫_ℂ - ⟪A η, J ξ⟫_ℂ

/-- The equality follows by differentiating the same scalar function
in a vacuum representation and in a moving pair of vectors. -/
theorem weakBracket_of_orbit {J A B : E → E} {η ξ Ω : E} {u v w z : ℝ → E}
    {Y : E →L[ℝ] E} (hu : HasDerivAt u (-J η) 0) (hv : HasDerivAt v (-J ξ) 0)
    (hu₀ : u 0 = η) (hw₀ : w 0 = A ξ) (hw : ContinuousAt w 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪η, w t⟫_ℂ = ⟪A η, v t⟫_ℂ)
    (hz : HasDerivAt z (B Ω) 0) (hy : Y (B Ω) = B ξ)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪u t, w t⟫_ℂ = ⟪η, Y (z t)⟫_ℂ) :
    WeakBracket J A B η ξ := by
  have h₁ := weak_orbit_derivative hu hv hw (a := A η) (by rwa [hu₀])
  have h₂ := (hasDerivAt_const (0 : ℝ) η).inner ℂ (Y.hasFDerivAt.comp_hasDerivAt 0 hz)
  have h := (h₂.congr_of_eventuallyEq he).unique h₁
  simpa only [WeakBracket, hy, inner_zero_left, add_zero, hw₀,
    inner_neg_left, inner_neg_right, sub_eq_add_neg] using h

end UniqueCFT.Diamond
end
