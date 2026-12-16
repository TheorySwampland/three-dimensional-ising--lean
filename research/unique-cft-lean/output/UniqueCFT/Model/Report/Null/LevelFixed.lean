module

public import UniqueCFT.Model.Report.Null.LevelProjection
public import UniqueCFT.Lattice.Report.Null.OrthogonalFixed
public import UniqueCFT.Lattice.Report.Null.Coefficient

/-! Scalar extension of the orthogonal projection onto spin-even,
cubically invariant states. A deformed linear operator compatible
with the generating reflections descends through this projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial
open scoped RealInnerProductSpace TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (A : Type) [CommRing A] [Algebra ℝ A]

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

def levelProject (d : ℝ) :=
  (symmetricProjection hμ hcf d).toLinearMap.baseChange A

def levelInclude (d : ℝ) :=
  (symmetricLevel hμ hcf d).subtype.baseChange A

theorem levelProject_include (d : ℝ) (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf d)) :
    levelProject hμ hcf A d (levelInclude hμ hcf A d y) = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [levelProject,levelInclude,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact congrArg (a ⊗ₜ[ℝ] ·) (symmetricProjection_self hμ hcf x)
  | add x y hx hy => rw [map_add,map_add,hx,hy]

inductive Generator where
  | parity
  | single (i : Fin 3)
  | exchange (i j : Fin 3) (hij : i ≠ j)

def levelAction (d : ℝ) : Generator → Module.End ℝ (level hcf.1 d)
  | .parity => levelSpin hμ hcf d
  | .single i => levelReflect hμ hcf d (axis i)
  | .exchange i j _ => levelReflect hμ hcf d (axis j - axis i)

variable {d : ℝ}

theorem levelAction_inner (g : Generator) (x y : level hcf.1 d) :
    ⟪levelAction hμ hcf d g x,y⟫ = ⟪x,levelAction hμ hcf d g y⟫ := by
  have hs (z : Point 2) :
      ⟪reflect hμ z x.val,y.val⟫ = ⟪x.val,reflect hμ z y.val⟫ := by
    rw [← (reflect hμ z).inner_map_map (reflect hμ z x.val) y.val,reflect_twice]
  cases g with
  | parity =>
    change ⟪spin hμ x.val,y.val⟫ = ⟪x.val,spin hμ y.val⟫
    rw [← (spin hμ).inner_map_map (spin hμ x.val) y.val,spin_twice]
  | single i => exact hs _
  | exchange i j _ => exact hs _

theorem levelAction_fixed (x : level hcf.1 d) :
    x ∈ symmetricLevel hμ hcf d ↔ ∀ g, levelAction hμ hcf d g x = x := by
  constructor
  · rintro ⟨hs,hc⟩ g
    cases g with
    | parity => exact Subtype.ext hs
    | single i => exact Subtype.ext (hc.axis i)
    | exchange i j h => exact Subtype.ext (hc.swap i j h)
  intro h
  exact ⟨congrArg Subtype.val (h .parity),fun i => congrArg Subtype.val (h (.single i)),
    fun i j hij => congrArg Subtype.val (h (.exchange i j hij))⟩

theorem levelProject_commute (C : Module.End A (A ⊗[ℝ] ↥(level hcf.1 d)))
    (hs : ∀ x, C ((levelSpin hμ hcf d).baseChange A x) = (levelSpin hμ hcf d).baseChange A (C x))
    (ha : ∀ i x, C ((levelReflect hμ hcf d (axis i)).baseChange A x) =
      (levelReflect hμ hcf d (axis i)).baseChange A (C x))
    (he : ∀ i j, i ≠ j → ∀ x, C ((levelReflect hμ hcf d (axis j-axis i)).baseChange A x) =
      (levelReflect hμ hcf d (axis j-axis i)).baseChange A (C x))
    (y : A ⊗[ℝ] ↥(level hcf.1 d)) :
    levelProject hμ hcf A d (C y) =
      levelProject hμ hcf A d (C (levelInclude hμ hcf A d (levelProject hμ hcf A d y))) := by
  have := finite_level hμ hcf.1 d
  refine projection_fixed A (symmetricLevel hμ hcf d) (levelAction hμ hcf d)
    (levelAction_inner hμ hcf) (levelAction_fixed hμ hcf) C ?_ y
  intro g
  cases g with
  | parity => exact hs
  | single i => exact ha i
  | exchange i j h => exact he i j h


private theorem fixed_projection [FiniteDimensional ℝ A] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Submodule ℝ H) [CompleteSpace S]
    (G : Generator → Module.End ℝ H) (hS : ∀ x, x ∈ S ↔ ∀ g, G g x = x)
    (y : A ⊗[ℝ] H) (ht : ∀ g, (G g).baseChange A y = y) :
    S.subtype.baseChange A (S.orthogonalProjectionOnto.toLinearMap.baseChange A y) = y := by
  apply sub_eq_zero.mp
  refine coefficient_ext _ fun l => ?_
  have hu : coefficient l y ∈ S := by
    refine (hS _).mpr fun g => ?_
    rw [← coefficient_baseChange l (G g) y,ht]
  rw [map_sub,sub_eq_zero,coefficient_baseChange,coefficient_baseChange]
  exact Submodule.starProjection_eq_self_iff.mpr hu

theorem levelInclude_fixed [FiniteDimensional ℝ A] (y : A ⊗[ℝ] ↥(level hcf.1 d))
    (hs : (levelSpin hμ hcf d).baseChange A y = y)
    (ha : ∀ i, (levelReflect hμ hcf d (axis i)).baseChange A y = y)
    (he : ∀ i j, i ≠ j → (levelReflect hμ hcf d (axis j-axis i)).baseChange A y = y) :
    levelInclude hμ hcf A d (levelProject hμ hcf A d y) = y := by
  have ht (g : Generator) : (levelAction hμ hcf d g).baseChange A y = y := by
    cases g with
    | parity => exact hs
    | single i => exact ha i
    | exchange i j h => exact he i j h
  exact fixed_projection A (symmetricLevel hμ hcf d) (levelAction hμ hcf d)
    (levelAction_fixed hμ hcf) y ht

end UniqueCFT.Report.Null
end
