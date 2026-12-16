module

public import UniqueCFT.Conformal.Radial.ScalarLevel
public import UniqueCFT.Model.Report.Null.LevelParity

/-! The physical projection onto the symmetric energy space is
unchanged by the spin and spatial involutions and every generator
of the cubic group. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def levelReflect (d : ℝ) (y : Point 2) : Module.End ℝ (level hcf.1 d) where
  toFun x := ⟨reflect hμ y x.val,(mem_level_iff hμ hcf).mpr
    (((mem_level_iff hμ hcf).mp x.property).reflect_mode hμ y)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem levelReflect_val (y : Point 2) (x : level hcf.1 d) :
    (levelReflect hμ hcf d y x).val = reflect hμ y x.val := rfl

theorem symmetricProjection_fixed (T : _root_.UniqueCFT.Radial.Space μ →ₗᵢ[ℝ]
    _root_.UniqueCFT.Radial.Space μ) (ht : ∀ v : symmetricLevel hμ hcf d, T v.val.val = v.val.val)
    {x y : level hcf.1 d} (hy : y.val = T x.val) :
    symmetricProjection hμ hcf d y = symmetricProjection hμ hcf d x := by
  apply ext_inner_right ℝ
  intro v
  rw [symmetricProjection_inner,symmetricProjection_inner]
  change ⟪y.val,v.val.val⟫ = ⟪x.val,v.val.val⟫
  rw [hy,← T.inner_map_map x.val,ht]

theorem symmetricProjection_spin (x : level hcf.1 d) :
    symmetricProjection hμ hcf d (levelSpin hμ hcf d x) = symmetricProjection hμ hcf d x :=
  symmetricProjection_fixed hμ hcf (spin hμ) (fun v => v.property.1) rfl

theorem symmetricProjection_invert (x : level hcf.1 d) :
    symmetricProjection hμ hcf d (levelInvert hμ hcf d x) = symmetricProjection hμ hcf d x :=
  symmetricProjection_fixed hμ hcf (invert hμ) (fun v => v.property.2.invert_fixed) rfl

theorem symmetricProjection_axis (i : Fin 3) (x : level hcf.1 d) :
    symmetricProjection hμ hcf d (levelReflect hμ hcf d (axis i) x) =
      symmetricProjection hμ hcf d x :=
  symmetricProjection_fixed hμ hcf (reflect hμ _) (fun v => v.property.2.axis i) rfl

theorem symmetricProjection_swap {i j : Fin 3} (hij : i ≠ j) (x : level hcf.1 d) :
    symmetricProjection hμ hcf d (levelReflect hμ hcf d (axis j-axis i) x) =
      symmetricProjection hμ hcf d x :=
  symmetricProjection_fixed hμ hcf (reflect hμ _) (fun v => v.property.2.swap i j hij) rfl

theorem symmetricProjection_reflect (hd : d ≤ 3) (y : Point 2) (x : level hcf.1 d) :
    symmetricProjection hμ hcf d (levelReflect hμ hcf d y x) =
      symmetricProjection hμ hcf d x :=
  symmetricProjection_fixed hμ hcf (reflect hμ y) (fun v => symmetric_scalar hμ hcf hd v y) rfl

end UniqueCFT.Report.Null
end
