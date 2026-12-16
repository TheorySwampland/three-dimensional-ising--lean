module

public import UniqueCFT.Lattice.Report.Arc.Bound.Factor
public import UniqueCFT.Lattice.Report.Arc.Bound.Radius
public import UniqueCFT.Lattice.Report.Arc.Bound.Cluster
import Mathlib.Tactic.Positivity

/-! The spatial product of report weights has only polynomial
growth after its real probability has been extracted. The same
is true after inclusion of the prior correction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {n : ℕ}
    {B : Null.Base A} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y)

theorem product_component :
    Component (n := n) w (fun j x _ z => product a T j x z) := by
  intro l
  let K := fun t : Response.Block.Table n Y × Y => adjusted T t.1 t.2
  obtain ⟨C,hC,h⟩ := bounded_product B K (fun t => adjusted_one T _ _) l
  refine ⟨3*B.order,C*9^B.order,by positivity,fun j x => ⟨fun _ z => ?_,?_⟩⟩
  · exact (h (box j) (fun i => (panel n j a z i,x i))).trans (count_growth hC B.order j)
  intro m _ _ _ _ _
  have hp := w.pos
  rw [sub_self,abs_zero]
  positivity

theorem scaled_component [FiniteDimensional ℝ A] : Component w (scaled w a q T) :=
  (correction_component w a q B n).mul (product_component w a T)

end UniqueCFT.Report.Arc.Posterior
end
