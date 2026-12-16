module

public import UniqueCFT.Field.GNS.Unitary
public import UniqueCFT.Field.GNS.Continuity
public import UniqueCFT.Geometry.Wedge.Net

/-! Identification of physical Minkowski coordinates with the two null
coordinates used by the cut net. The physical GNS translations give
the strongly continuous action required in the wedge argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Geometry
open scoped Topology

/-- In the (t,z,x) frame, q = z - t and v = z + t. -/
def nullFrame : Point 2 ≃L[ℝ] Wedge.Point where
  toFun p := Wedge.ofSpaceTime (p 0) (p 1) (p 2)
  invFun y := ![(y.2.2-y.1)/2, (y.2.2+y.1)/2, y.2.1]
  map_add' := by intro p q; ext <;> simp [Wedge.ofSpaceTime] <;> ring
  map_smul' := by intro c p; ext <;> simp [Wedge.ofSpaceTime] <;> ring
  left_inv := by
    intro p
    funext i
    fin_cases i <;> norm_num [Wedge.ofSpaceTime]
  right_inv := by
    intro y
    ext <;> norm_num [Wedge.ofSpaceTime] <;> ring
  continuous_toFun := by unfold Wedge.ofSpaceTime; fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num <;> fun_prop

theorem nullFrame_spacelike (x y : Point 2) :
    Wedge.spacelike (nullFrame x) (nullFrame y) ↔
      (x 0 - y 0)^2 < (x 1 - y 1)^2 + (x 2 - y 2)^2 :=
  Wedge.spacelike_iff _ _ _ _ _ _

variable (R : WightmanFamily 2)

/-- The translation datum used for strongly closed wedge inclusions. -/
def wedgeTranslation : Wedge.Translation (GNS.space R) where
  op y := GNS.translation R (nullFrame.symm y)
  zero := by rw [map_zero, GNS.translation_zero]
  add a b := by rw [map_add, GNS.translation_add]; rfl
  iso y := (GNS.translationUnitary R (nullFrame.symm y)).isometry
  strong ξ := ((GNS.continuous_translation R ξ).comp nullFrame.symm.continuous).continuousAt

/-- The preimage convention for shifted regions turns into an ordinary
unitary conjugation in physical coordinates. -/
theorem conjugate_net {A : Set Wedge.Point → VonNeumannAlgebra (GNS.space R)}
    (h : (wedgeTranslation R).Covariant A) (x : Point 2) (S : Set Wedge.Point) :
    Wedge.conjugate (GNS.translationUnitary R x) (A S) =
      A (Wedge.shifted (-(nullFrame x)) S) := by
  apply VonNeumannAlgebra.ext
  intro B
  rw [Wedge.mem_conjugate, h]
  change _ ↔ GNS.translation R (nullFrame.symm (-nullFrame x)) * B *
    GNS.translation R (nullFrame.symm (- -nullFrame x)) ∈ A S
  rw [neg_neg, map_neg, ContinuousLinearEquiv.symm_apply_apply]
  rfl

end UniqueCFT.Diamond
end
