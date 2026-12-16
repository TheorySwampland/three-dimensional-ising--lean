module

public import UniqueCFT.Lattice.Report.Arc.Resampling
public import UniqueCFT.Lattice.Report.Arc.Posterior

/-! The logarithmic derivative of an actual report is defined by its
invertible probability in the target algebra. It has zero conditional
mean in every input row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} (c : Base B) (π : A →ₐ[ℝ] B)
    (T : Reading b n Y)

def Reading.project (T : Reading b n Y) (c : Base B) (π : A →ₐ[ℝ] B) : Reading c n Y where
  value z y := π (T.value z y)
  positive z y := by rw [residue_project b c π]; exact T.positive _ _
  total z := by rw [←map_sum,T.total,map_one]

@[simp] theorem Reading.project_value (z : Response.Block.Table n Y) (y : Y) :
    (T.project c π).value z y = π (T.value z y) := rfl

theorem Reading.Matches.project {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading b n P.menu.A}
    (h : T.Matches D q) :
    (T.project c π).Matches D (π.toLinearMap.rTensor _ q) := by
  intro z y
  rw [Reading.project_value,residue_project b c π,realPart_project b c π]
  exact h z y

namespace Differential

def logScore (D : Differential A B) (c : Base B) (T : Reading b n Y)
    (z : Response.Block.Table n Y) (y : Y) : B :=
  Posterior.inverse c (D.project (T.value z y)) * D.dot (T.value z y)

variable (D : Differential A B)

theorem logScore_weight (z : Response.Block.Table n Y) (y : Y) :
    D.project (T.value z y) * D.logScore c T z y = D.dot (T.value z y) := by
  have hp : 0 < c.residue (D.project (T.value z y)) := (T.project c D.project).positive z y
  rw [logScore,←mul_assoc,mul_comm (D.project _),Posterior.inverse_mul c hp,one_mul]

theorem logScore_zero (z : Response.Block.Table n Y) :
    ∑ y, (T.project c D.project).value z y * D.logScore c T z y = 0 := by
  simp only [Reading.project_value,D.logScore_weight,←map_sum,T.total,D.dot_one]

end Differential

end UniqueCFT.Report.Arc
end
