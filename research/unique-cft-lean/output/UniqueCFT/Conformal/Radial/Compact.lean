module

public import UniqueCFT.Conformal.Radial.Semigroup
public import UniqueCFT.Conformal.Radial.Smooth
public import UniqueCFT.Analysis.CompactBound.Frame
public import UniqueCFT.Analysis.CompactBound.Approximation

/-! The separated-ball estimate makes the positive-time operators
smoothing and compact. The finite orthonormal bound is also sufficient
for all eigenvalue counting arguments at a positive threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

include hμ

theorem S_bound (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space μ, ∀ᵐ ω ∂μ.toMeasure, |(S hs t x).val ω| ≤ C * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := smooth_inside hμ (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  refine ⟨C,hC,fun x => ?_⟩
  have hx := move_inside hs (below_inside μ x.property) t
  rw [mul_one] at hx
  have hu := h _ hx
  rw [(move hs t).norm_map] at hu
  exact hu

theorem S_frame (ht : 0 < t) :
    ∃ B : ℝ, ∀ {n : ℕ} {u : Fin n → Space μ}, Orthonormal ℝ u →
      ∑ i, ‖S hs t (u i)‖^2 ≤ B := by
  obtain ⟨C,_,hc⟩ := S_bound hμ hs ht
  refine ⟨C^2,fun {_} {_} hu => ?_⟩
  exact CompactBound.frame (A := (sphere μ).subtypeL.comp (S hs t)) hc hu

theorem S_compact (ht : 0 < t) : IsCompactOperator (S hs t) := by
  obtain ⟨_,h⟩ := S_frame hμ hs ht
  exact CompactBound.compact_of_frame h

end UniqueCFT.Radial
end
