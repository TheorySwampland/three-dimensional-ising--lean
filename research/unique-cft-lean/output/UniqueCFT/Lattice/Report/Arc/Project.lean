module

public import UniqueCFT.Lattice.Report.Arc.Score

/-! The exact posterior of a finite panel commutes with coefficient
projection. Projection can therefore precede the limit in the
finite-volume response identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A}

namespace Posterior

variable (c : Base B) (π : A →ₐ[ℝ] B) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (size n j))

theorem project_likelihood :
    π (likelihood a T j x z) = likelihood a (T.project c π) j x z := by
  simp only [likelihood,map_prod,Reading.project_value]

theorem project_weight :
    π (weight w a q T j x e z) =
      weight w a (π.toLinearMap.rTensor _ q) (T.project c π) j x e z := by
  rw [weight,weight,map_mul,mass_project b c π,project_likelihood c π]

theorem project_partition :
    π (partition w a q T j x e) =
      partition w a (π.toLinearMap.rTensor _ q) (T.project c π) j x e := by
  simp only [partition,map_sum,project_weight c π]

theorem project_mass :
    π (mass w a q T j x e z) =
      mass w a (π.toLinearMap.rTensor _ q) (T.project c π) j x e z := by
  have hi := project_inverse π (normFactor_mul w a q T j x e)
    (normFactor_mul w a (π.toLinearMap.rTensor _ q) (T.project c π) j x e)
    (project_partition c π w a q T j x e)
  rw [mass,mass,map_mul,hi,project_weight c π]

theorem project_expect (f : (Site → Y) → A) :
    π (expect w a q T j x e f) =
      expect w a (π.toLinearMap.rTensor _ q) (T.project c π) j x e (fun y => π (f y)) := by
  simp only [expect,map_sum,map_mul,project_mass c π]

end Posterior

end UniqueCFT.Report.Arc
end
