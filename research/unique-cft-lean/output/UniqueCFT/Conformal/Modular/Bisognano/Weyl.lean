module

public import UniqueCFT.Conformal.Modular.Bisognano.WeylRotation
public import UniqueCFT.Conformal.Modular.Bisognano.WeylAction
public import UniqueCFT.Geometry.Wedge.Weyl

/-! The null-coordinate Weyl action on the physical magnetic net.
A transverse translation followed by a central translation is
composed with an ordinary proper orthochronous null rotation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Geometry GNS.Spectrum

variable (R : WightmanFamily 2)

/-- Pure translation along the increasing null coordinate. -/
def verticalFlow : Wedge.Flow (Wedge.Motion (GNS.space R)) where
  atTime c := GNS.translationUnitary R (Diamond.nullFrame.symm (0, 0, c))
  add s t := by
    rw [show ((0, 0, s + t) : Wedge.Point) = (0, 0, s) + (0, 0, t) by ext <;> simp,
      map_add, GNS.translationUnitary_add]

theorem vertical_action (c : ℝ) :
    Implements R (verticalFlow R c) (Wedge.nullMove 0 0 c) := by
  rw [show Wedge.nullMove 0 0 c = fun x : Wedge.Point => x + (0, 0, c) by
    funext x; ext <;> simp [Wedge.nullMove]]
  exact Implements.translation R _

theorem rotation_action (b : ℝ) :
    Implements R (NullRotation.unitary R b) (Wedge.nullMove 0 b 0) := by
  refine ⟨(NullRotation.rotation b).toHomeomorph, NullRotation.letter b,
    NullRotation.relabel R b, NullRotation.coordinates b, ?_⟩
  intro f x
  change f ((NullRotation.rotation b).symm (NullRotation.rotation b x)) = f x
  rw [ContinuousLinearEquiv.symm_apply_apply]

def weylOperator (a b : ℝ) : Wedge.Motion (GNS.space R) :=
  GNS.translationUnitary R (Diamond.nullFrame.symm (0, a, a*b)) * NullRotation.unitary R b

theorem weyl_action (a b : ℝ) :
    Implements R (weylOperator R a b) (Wedge.weylMove a b) := by
  have he : Wedge.weylMove a b =
      (fun x : Wedge.Point => x + (0, a, a*b)) ∘ Wedge.nullMove 0 b 0 := by
    funext x
    ext <;> simp [Wedge.weylMove, Wedge.nullMove]
    ring
  rw [he]
  exact (Implements.translation R _).mul (rotation_action R b)

def weyl : Wedge.Weyl (Wedge.Motion (GNS.space R)) where
  vertical := verticalFlow R
  op := weylOperator R
  product a b d e := ((weyl_action R a b).mul (weyl_action R d e)).eq
    ((vertical_action R _).mul (weyl_action R _ _)) (Wedge.weylMove_product a b d e)
  central a b t := by
    apply ((weyl_action R a b).mul (vertical_action R t)).eq
      ((vertical_action R t).mul (weyl_action R a b))
    intro x
    ext <;> simp [Wedge.weylMove, Wedge.nullMove]
    ring

theorem vacuum_weyl (a b : ℝ) : (weyl R).op a b (GNS.vacuum R) = GNS.vacuum R :=
  (weyl_action R a b).vacuum

theorem vacuum_vertical (c : ℝ) : (weyl R).vertical c (GNS.vacuum R) = GNS.vacuum R :=
  (vertical_action R c).vacuum

theorem weyl_image (a b : ℝ) (O : Set Wedge.Point) :
    Wedge.conjugate ((weyl R).op a b) (Edge.localAlg R (Diamond.nullFrame ⁻¹' O)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' (Wedge.weylMove a b '' O)) :=
  (weyl_action R a b).image O

theorem vertical_image (c : ℝ) (O : Set Wedge.Point) :
    Wedge.conjugate ((weyl R).vertical c) (Edge.localAlg R (Diamond.nullFrame ⁻¹' O)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' (Wedge.nullMove 0 0 c '' O)) :=
  (vertical_action R c).image O

theorem boost_weyl (r : ℝ) (hr : 0 < r) (a b : ℝ) :
    boostUnitary R 0 (Real.log r) * (weyl R).op a b =
      (weyl R).op a (r*b) * boostUnitary R 0 (Real.log r) :=
  ((Implements.boost R hr).mul (weyl_action R a b)).eq
    ((weyl_action R a (r*b)).mul (Implements.boost R hr)) (Wedge.boost_weyl hr a b)

theorem boost_vertical (r : ℝ) (hr : 0 < r) (c : ℝ) :
    boostUnitary R 0 (Real.log r) * (weyl R).vertical c =
      (weyl R).vertical (r*c) * boostUnitary R 0 (Real.log r) := by
  apply ((Implements.boost R hr).mul (vertical_action R c)).eq
    ((vertical_action R (r*c)).mul (Implements.boost R hr))
  intro x
  ext <;> simp [Wedge.boost, Wedge.nullMove, mul_add]

end UniqueCFT.Modular.Bisognano
end
