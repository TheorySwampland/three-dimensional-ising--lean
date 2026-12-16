module

public import UniqueCFT.Conformal.Radial.CubicScalar
public import UniqueCFT.Conformal.Radial.Level
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The symmetric part of an energy eigenspace, with the induced
physical inner product. At energy three every element is a scalar
primary by the even mirror gap and the small-rotation estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ)

abbrev HilbertPart (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Submodule ℝ E

def symmetricLevel (d : ℝ) : HilbertPart (level hcf.1 d) where
  carrier := {u | Even hμ u.val ∧ CubicInvariant hμ u.val}
  zero_mem' := ⟨map_zero _,fun _ => map_zero _,fun _ _ _ => map_zero _⟩
  add_mem' := by
    rintro u v ⟨hu,hcu⟩ ⟨hv,hcv⟩
    refine ⟨(map_add _ _ _).trans (congrArg₂ (· + ·) (show spin hμ u.val = _ from hu)
      (show spin hμ v.val = _ from hv)),?_,?_⟩
    · exact fun i => (map_add _ _ _).trans (congrArg₂ (· + ·) (hcu.axis i) (hcv.axis i))
    exact fun i j h => (map_add _ _ _).trans (congrArg₂ (· + ·) (hcu.swap i j h) (hcv.swap i j h))
  smul_mem' := by
    rintro c u ⟨hu,hc⟩
    refine ⟨(map_smul _ _ _).trans (congrArg (c • ·) (show spin hμ u.val = u.val from hu)),?_,?_⟩
    · exact fun i => (map_smul _ _ _).trans (congrArg (c • ·) (hc.axis i))
    exact fun i j h => (map_smul _ _ _).trans (congrArg (c • ·) (hc.swap i j h))

abbrev scalarLevel := symmetricLevel hμ hcf 3

theorem mem_symmetricLevel_iff (u : level hcf.1 d) :
    u ∈ symmetricLevel hμ hcf d ↔ Even hμ u.val ∧ CubicInvariant hμ u.val := Iff.rfl

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

instance symmetric_finite (d : ℝ) : FiniteDimensional ℝ (symmetricLevel hμ hcf d) := by
  have := finite_level hμ hcf.1 d
  exact FiniteDimensional.of_injective (symmetricLevel hμ hcf d).subtype
    (symmetricLevel hμ hcf d).subtype_injective

instance symmetric_complete (d : ℝ) : CompleteSpace (symmetricLevel hμ hcf d) :=
  FiniteDimensional.completeSpace ℝ _

def symmetricProjection (d : ℝ) : level hcf.1 d →L[ℝ] ↥(symmetricLevel hμ hcf d) :=
  (symmetricLevel hμ hcf d).orthogonalProjectionOnto

@[simp] theorem symmetricProjection_self (u : symmetricLevel hμ hcf d) :
    symmetricProjection hμ hcf d u.val = u :=
  Subtype.ext (Submodule.starProjection_eq_self_iff.mpr u.property)

theorem symmetricProjection_inner (u : level hcf.1 d) (v : symmetricLevel hμ hcf d) :
    ⟪symmetricProjection hμ hcf d u,v⟫ = ⟪u,v.val⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _

theorem symmetricProjection_bound (u : level hcf.1 d) :
    ‖symmetricProjection hμ hcf d u‖ ≤ ‖u‖ :=
  (symmetricLevel hμ hcf d).norm_orthogonalProjectionOnto_apply_le u

theorem symmetric_primary (hd : d ≤ 3) (u : symmetricLevel hμ hcf d) :
    Primary hμ hcf.1 d u.val.val :=
  u.property.2.primary ((mem_level_iff hμ hcf).mp u.val.property) hd u.property.1

theorem symmetric_scalar (hd : d ≤ 3) (u : symmetricLevel hμ hcf d) :
    Scalar hμ u.val.val :=
  u.property.2.scalar hμ hcf (symmetric_primary hμ hcf hd u) hd

theorem scalar_primary (u : scalarLevel hμ hcf) : Primary hμ hcf.1 3 u.val.val :=
  symmetric_primary hμ hcf le_rfl u

theorem scalar_fixed (u : scalarLevel hμ hcf) : Scalar hμ u.val.val :=
  symmetric_scalar hμ hcf le_rfl u

end UniqueCFT.Radial
end
