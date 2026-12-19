module

public import StressTensor.IsingIII.EvenCurrent.Frame.Action

/-! Coordinate-plane covariance determines the action of any pair of
nontrivial Householder reflections on any rank. Each reflection is first
combined with central inversion. The two inversions cancel in the product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {m : ℕ} {J : Rank.Index m → Space μ}

namespace Frame

private theorem rotate_mirror (i j : Fin 3) (t : ℝ) (w : Point 2) :
    -householder (planeTurn i j t w) * Primary.Frame.rotation i j t =
      Primary.Frame.rotation i j t * -householder w := by
  have he (v : Point 2) : householder v = inversionMatrix v := by
    rw [inversionMatrix, UniqueCFT.radius_sq, householder]
  rw [Matrix.neg_mul, Matrix.mul_neg, ← Primary.Frame.rotation_apply, he, he,
    TwoPoint.reflection_rotate (Primary.Frame.rotation_orthogonal i j t)]

variable (hJ : Rank.Covariant hμ J)
include hJ

private theorem axis_inverted (z : Rank.Index m) :
    invert hμ (reflect hμ (axis 0) (J z)) = act (-householder (axis 0)) J z := by
  rw [inverted_axis_turn, hJ 1 2 (by decide), ← inverted_axis_matrix, act_rotation]

private theorem rotate_inverted {w : Point 2}
    (hw : ∀ z, invert hμ (reflect hμ w (J z)) = act (-householder w) J z)
    {i j : Fin 3} (hij : i < j) (t : ℝ) (z : Rank.Index m) :
    invert hμ (reflect hμ (planeTurn i j t w) (J z)) =
      act (-householder (planeTurn i j t w)) J z := by
  let Q := Primary.Frame.rotation i j t
  have hr (v : Rank.Index m) : turn hμ i j t (J v) = act Q J v := by
    rw [hJ i j hij, show Q = _ from rfl, act_rotation]
  suffices (fun v => invert hμ (reflect hμ (planeTurn i j t w) (J v))) =
      act (-householder (planeTurn i j t w)) J from congrFun this z
  apply act_injective (Primary.Frame.rotation_orthogonal i j t)
  funext v
  rw [← act_isometry (invert hμ) Q (fun r => reflect hμ (planeTurn i j t w) (J r)),
    ← act_isometry (reflect hμ (planeTurn i j t w)) Q J, ← hr, Primary.Frame.turn_reflect,
    invert_turn, hw, act_isometry, funext hr, act_mul, act_mul, rotate_mirror]

/-- The rotation which negates a Householder matrix acts on the sphere
by the reflection followed by central inversion, for every tensor rank. -/
theorem inverted_reflection {w : Point 2} (hw : w ≠ 0) (z : Rank.Index m) :
    invert hμ (reflect hμ w (J z)) = act (-householder w) J z := by
  obtain ⟨a, b, r, hr, rfl⟩ := Primary.Frame.decompose w hw
  have h₁ := rotate_inverted hμ hJ (axis_inverted hμ hJ) (i := 0) (j := 1) (by decide) a
  have h₂ := rotate_inverted hμ hJ h₁ (i := 1) (j := 2) (by decide) b
  have hm (x : Point 2) : householder (r • x) = householder x :=
    congrArg UniqueCFT.Coupling.Rigid.Q (mirror_normal_smul x hr)
  rw [hm, reflect_normal_smul hμ _ hr, h₂]

end Frame

/-- The proper rotation obtained by two reflections acts by the product
of their matrices in the same order in every Cartesian slot. -/
theorem reflect_pair (hJ : Rank.Covariant hμ J) {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (z : Rank.Index m) :
    reflect hμ u (reflect hμ v (J z)) =
      ∑ w, (∏ k, (householder u * householder v) (w k) (z k)) • J w := by
  have he (x : Space μ) : invert hμ (reflect hμ u (invert hμ x)) = reflect hμ u x := by
    rw [invert_reflect, invert_twice]
  rw [← he, Frame.inverted_reflection hμ hJ hv, Frame.act_isometry, Frame.act_isometry,
    funext (Frame.inverted_reflection hμ hJ hu), Frame.act_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  rfl

end StressTensor.IsingIII.EvenCurrent
end
