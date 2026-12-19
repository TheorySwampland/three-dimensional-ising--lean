module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
public import UniqueCFT.Conformal.Radial.Cubic
import StressTensor.TwoPoint.Span
import Mathlib.Tactic.Linarith

/-! A coordinate dyad is fixed as a polarization by all three coordinate
mirrors. Its image in a pseudotensor multiplet is therefore odd under each
of them. One dyad determines all unit dyads by reflection. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Matrix UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

/-- A dimension-three spin-two multiplet with the determinant character.
The reflection law only concerns nonzero normals. -/
structure Multiplet (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (W : Tensor →ₗ[ℝ] Space μ) : Prop where
  symmetric : ∀ A, W A.transpose = W A
  traceless : W 1 = 0
  even : ∀ A, UniqueCFT.Radial.Even hμ (W A)
  mirror : ∀ (w : Point 2), w ≠ 0 → ∀ A, W (transform (householder w) A) = -reflect hμ w (W A)
  mode : ∀ A, Mode hs 3 (W A)

namespace Multiplet

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {W : Tensor →ₗ[ℝ] Space μ}

theorem axis_odd (hW : Multiplet hμ hs W) (i : Fin 3) :
    reflect hμ (axis i) (W (vecMulVec (axis 0) (axis 0))) = -W (vecMulVec (axis 0) (axis 0)) := by
  have hn : axis i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  have he : transform (householder (axis i)) (vecMulVec (axis 0) (axis 0)) =
      vecMulVec (axis 0) (axis 0) := by
    rw [TwoPoint.transform_dyad, ← mirror_motion]
    ext j k
    rw [vecMulVec_apply, vecMulVec_apply, mirror_axis, mirror_axis]
    by_cases hj : j = 0
    · subst j
      by_cases hk : k = 0
      · subst k
        split <;> simp
      simp [axis_other (Ne.symm hk)]
    simp [axis_other (Ne.symm hj)]
  have h := hW.mirror _ hn (vecMulVec (axis 0) (axis 0))
  rw [he] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- If the first diagonal entry vanishes, every symmetric reading vanishes.
The case of equal directions is handled without using the zero normal. -/
theorem zero_of_axis (hW : Multiplet hμ hs W) (h0 : W (vecMulVec (axis 0) (axis 0)) = 0) :
    W = 0 := by
  have hd (e : Point 2) (he : radius e = 1) : W (vecMulVec e e) = 0 := by
    by_cases h : axis 0 = e
    · rw [← h, h0]
    have hm : (UniqueCFT.Radial.mirror (axis 0 - e)).motion (axis 0) = e :=
      mirror_compare (by rw [axis_sqLength, ← UniqueCFT.radius_sq e, he, one_pow])
    have ht := hW.mirror _ (sub_ne_zero.mpr h) (vecMulVec (axis 0) (axis 0))
    rwa [TwoPoint.transform_dyad, ← mirror_motion, hm, h0, map_zero, neg_zero] at ht
  apply LinearMap.ext
  intro B
  rw [LinearMap.zero_apply]
  apply ext_inner_left ℝ
  intro z
  rw [inner_zero_right]
  let L : Tensor →ₗ[ℝ] ℝ := (innerSL ℝ z).toLinearMap.comp W
  have hsymm : (B + B.transpose).IsSymm := by
    show (B + B.transpose).transpose = _
    rw [transpose_add, transpose_transpose, add_comm]
  have hz := TwoPoint.vanish_of_unit_dyad L (map_add _) (fun c A => map_smul _ c A)
    (fun e he => by simp only [L, LinearMap.comp_apply, hd e he, map_zero]) _ hsymm
  have he : L B.transpose = L B := congrArg (innerSL ℝ z) (hW.symmetric B)
  rw [map_add, he] at hz
  change L B = 0
  linarith

end Multiplet

end StressTensor.IsingIII.RadialSpin.Pseudo
