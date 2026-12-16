module

public import UniqueCFT.Lattice.Report.Null.Scalar
public import UniqueCFT.Lattice.Report.Null.Layer
public import UniqueCFT.Lattice.Report.Arc.Divergence

/-! Read off the real part of each deformed map without coordinates
on the finite coefficient algebra. A projected invariant sector has
the same residual multiplier as its ambient level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E H N V : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℝ V]
    {B : Base A} {D : Mode ℝ E N H} {P : System B (D.scalar A)}

theorem Base.Small.residue_eq {F G : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H}
    (h : B.Small 1 (F-G)) (x : A ⊗[ℝ] E) :
    coefficient B.residue.toLinearMap (F x) = coefficient B.residue.toLinearMap (G x) := by
  have h₀ : B.annihilates 1 B.residue.toLinearMap := by
    intro a ha
    rw [pow_one] at ha
    exact ha
  have he := Base.coefficient_zero (h x) h₀
  rwa [LinearMap.sub_apply,map_sub,sub_eq_zero] at he

theorem Marker.residue_M (m : Marker P) (v : A ⊗[ℝ] H) :
    coefficient B.residue.toLinearMap (m.M v) = D.U (coefficient B.residue.toLinearMap v) :=
  (m.Mbase.residue_eq v).trans (coefficient_baseChange _ D.U v)

theorem Readout.residue_L (m : Readout P) (x : A ⊗[ℝ] E) :
    coefficient B.residue.toLinearMap (m.L x) = D.m (coefficient B.residue.toLinearMap x) :=
  (m.Lbase.residue_eq x).trans (coefficient_baseChange _ D.m x)

theorem Readout.residue_C (m : Readout P) (v : A ⊗[ℝ] H) :
    coefficient B.residue.toLinearMap (m.C v) = D.value • coefficient B.residue.toLinearMap v := by
  refine (m.Cbase.residue_eq v).trans ?_
  change coefficient B.residue.toLinearMap (algebraMap ℝ A D.value • v) = _
  rw [algebraMap_smul,map_smul]

theorem Marker.residue_section (m : Marker P) (j : V →ₗ[ℝ] H) (v : A ⊗[ℝ] V) :
    coefficient B.residue.toLinearMap (m.M (j.baseChange A v)) =
      D.U (j (coefficient B.residue.toLinearMap v)) := by
  rw [m.residue_M,coefficient_baseChange]

theorem Marker.residue_factor (m : Marker P) (j : V →ₗ[ℝ] H) (p : H →ₗ[ℝ] V)
    (h : ∀ x, p (j x) = x) (v : A ⊗[ℝ] V) :
    coefficient B.residue.toLinearMap (p.baseChange A (m.C (j.baseChange A v))) =
      D.value • coefficient B.residue.toLinearMap v := by
  rw [coefficient_baseChange,m.toReadout.residue_C,coefficient_baseChange,map_smul,h]

end UniqueCFT.Report.Null
end
