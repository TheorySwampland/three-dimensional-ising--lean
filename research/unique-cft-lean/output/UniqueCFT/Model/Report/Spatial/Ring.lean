module

public import UniqueCFT.Model.Report.Spatial.Plane
public import UniqueCFT.Model.Report.JetRatio

/-! Every finite-algebra point of the restricted plane has the
one-letter energy law and the two relabeling symmetries. Each real
coefficient lies in the same closed plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Spatial
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀) (G : MenuAction Cube.action P.menu)
    {A : Type} [CommRing A] [Algebra ℝ A] (z : A ⊗[ℝ] ↥(M.plane G))

theorem admissible_coefficient (l : A →ₗ[ℝ] ℝ) :
    Admissible G w a (coefficient l (M.embedArc ((M.plane G).subtype.baseChange A z))) := by
  rw [embedArc,coefficient_baseChange,coefficient_baseChange]
  exact M.admissible G (coefficient l z)

theorem fixed_ring :
    M.rotate.toLinearMap.baseChange A ((M.plane G).subtype.baseChange A z) =
      (M.plane G).subtype.baseChange A z := by
  induction z using TensorProduct.inductionOn with
  | tmul r y =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe,M.fixed_plane]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem admissible_ring :
    let q := (M.plane G).subtype.baseChange A z
    M.rotate.toLinearMap.baseChange A q = q ∧
      Resampling.RegularEnergy w a (M.embedArc q) ∧
      (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w (M.embedArc q) ∧
      ∀ g, (Cube.action.relabel G.act g).SymmetricRing w (M.embedArc q) :=
  ⟨M.fixed_ring G z,fun l => (M.admissible_coefficient G z l).consistent,
    fun l => (M.admissible_coefficient G z l).spin,
    fun g l => (M.admissible_coefficient G z l).cube g⟩

theorem embed_plane :
    M.embedArc ((M.plane G).subtype.baseChange A z) = (M.includePlane G).toLinearMap.baseChange A z := by
  rw [embedArc]
  induction z using TensorProduct.inductionOn with
  | tmul r y => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

end UniqueCFT.Report.Radial.JetChart
end
