module

public import UniqueCFT.Conformal.Radial.MirrorMotion
public import UniqueCFT.Conformal.Radial.ParityDerivative
public import UniqueCFT.Conformal.Radial.Primary

/-! Rotating a translation derivative rotates its direction. Hence
every energy level and every primary subspace is stable under spatial
reflection. No differentiability in the rotation parameter is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u v : Space μ}

theorem reflect_descendant (y : Point 2) (d : ℝ) (c : Point 2) (x : Space μ) :
    reflect hμ y (descendant hμ hs d c x) =
      descendant hμ hs d ((mirror y).motion c) (reflect hμ y x) := by
  rw [descendant,descendant,deriv_involution _ (reflect_twice hμ y)]
  simp only [reflect_fieldAt,mirror_smul]

variable {hs}

theorem Mode.reflect_mode (hu : Mode hs d u) (y : Point 2) : Mode hs d (reflect hμ y u) := by
  intro t ht
  rw [← reflect_S,hu t ht,map_smul]

theorem Primary.reflect_primary (hu : Primary hμ hs d u) (y : Point 2) :
    Primary hμ hs d (reflect hμ y u) := by
  refine ⟨hu.mode.reflect_mode hμ y,?_⟩
  intro w hw c
  rw [← (reflect hμ y).inner_map_map _ _,reflect_twice,reflect_descendant]
  exact hu.orthogonal _ (hw.reflect_mode hμ y) _

theorem Primary.spin_primary (hu : Primary hμ hs d u) : Primary hμ hs d (spin hμ u) := by
  refine ⟨hu.mode.spin_mode hμ,?_⟩
  intro w hw c
  rw [← (spin hμ).inner_map_map _ _,spin_twice,spin_descendant]
  exact hu.orthogonal _ (hw.spin_mode hμ) _

theorem Primary.invert_primary (hu : Primary hμ hs d u) : Primary hμ hs d (invert hμ u) := by
  refine ⟨hu.mode.invert_mode hμ,?_⟩
  intro w hw c
  rw [← (invert hμ).inner_map_map _ _,invert_twice,invert_descendant,inner_neg_right,
    hu.orthogonal _ (hw.invert_mode hμ) _,neg_zero]

theorem Primary.add (hu : Primary hμ hs d u) (hv : Primary hμ hs d v) :
    Primary hμ hs d (u+v) := by
  constructor
  · intro t ht
    rw [map_add,hu.mode _ ht,hv.mode _ ht,smul_add]
  · intro w hw c
    rw [inner_add_left,hu.orthogonal _ hw,hv.orthogonal _ hw,add_zero]

theorem Primary.sub (hu : Primary hμ hs d u) (hv : Primary hμ hs d v) :
    Primary hμ hs d (u-v) := by
  constructor
  · intro t ht
    rw [map_sub,hu.mode _ ht,hv.mode _ ht,smul_sub]
  · intro w hw c
    rw [inner_sub_left,hu.orthogonal _ hw,hv.orthogonal _ hw,sub_zero]

theorem Primary.smul (hu : Primary hμ hs d u) (c : ℝ) : Primary hμ hs d (c • u) := by
  constructor
  · intro t ht
    rw [map_smul,hu.mode _ ht,smul_comm]
  · intro w hw z
    exact (real_inner_smul_left u _ c).trans (by rw [hu.orthogonal _ hw,mul_zero])

end UniqueCFT.Radial
end
