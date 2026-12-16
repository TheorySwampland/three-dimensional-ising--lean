module

public import UniqueCFT.Conformal.Radial.MirrorComposition
public import UniqueCFT.Conformal.Radial.LineGeometry
public import UniqueCFT.Conformal.Radial.ParityPrimary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! It suffices to impose the six reflections generating the cube
symmetry group. Three commute and multiply to spatial inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {hs : IsScaleCovariant μ Δ} {u : Space μ}

@[simp] theorem axis_sqLength (i : Fin 3) : sqLength (axis i) = 1 := by
  rw [← radius_sq,radius_axis,one_pow]

@[simp] theorem dot_axis (x : Point 2) (i : Fin 3) : x ⬝ᵥ axis i = x i :=
  dotProduct_single_one x i

@[simp] theorem axis_dot (i : Fin 3) (x : Point 2) : axis i ⬝ᵥ x = x i := by
  rw [dotProduct_comm,dot_axis]

@[simp] theorem axis_self (i : Fin 3) : axis i i = 1 := by simp [axis]

theorem axis_other {i j : Fin 3} (h : i ≠ j) : axis i j = 0 := by simp [axis,h.symm]

theorem mirror_axis (i : Fin 3) (x : Point 2) (k : Fin 3) :
    (mirror (axis i)).motion x k = if k = i then -x k else x k := by
  rw [mirror_apply,dot_axis,axis_sqLength,div_one]
  by_cases h : k = i
  · subst k
    simp
    ring
  simp [h,axis_other (Ne.symm h)]

theorem invert_axis (x : Space μ) :
    reflect hμ (axis 0) (reflect hμ (axis 1) (reflect hμ (axis 2) x)) = invert hμ x := by
  apply Subtype.ext
  refine reflectLp_triple hμ (g := central) ?_ x.val
  intro y
  funext i
  rw [mirror_axis,mirror_axis,mirror_axis,central_apply,Pi.neg_apply]
  fin_cases i <;> norm_num

structure CubicInvariant (x : Space μ) : Prop where
  axis : ∀ i : Fin 3, reflect hμ (Radial.axis i) x = x
  swap : ∀ i j : Fin 3, i ≠ j → reflect hμ (Radial.axis j - Radial.axis i) x = x

def Scalar (x : Space μ) : Prop := ∀ y : Point 2, reflect hμ y x = x

variable {hμ}

theorem CubicInvariant.invert_fixed (h : CubicInvariant hμ u) : invert hμ u = u := by
  rw [← invert_axis,h.axis,h.axis,h.axis]

theorem Scalar.cubic (h : Scalar hμ u) : CubicInvariant hμ u :=
  ⟨fun _ => h _,fun _ _ _ => h _⟩

theorem CubicInvariant.primary (h : CubicInvariant hμ u) (hw : Mode hs d u)
    (hd : d ≤ 3) (he : Even hμ u) : Primary hμ hs d u :=
  hw.primary_of_parity hμ hd he h.invert_fixed

end UniqueCFT.Radial
end
