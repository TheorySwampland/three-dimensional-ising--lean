module

public import UniqueCFT.Lattice.Report.Arc.JetDifferential
public import UniqueCFT.Lattice.Report.Arc.Operator

/-! The two reductions to the tangent algebra agree on every marked
operator. The first reduction forgets the top order, and the second
embeds the result with zero tangent component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open TensorProduct
open scoped TensorProduct

variable {A B C E H : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [CommRing C] [Algebra ℝ C] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H]
    (p : Differential A B) (e : Differential B C) (d : Differential A C)

def constantMap (π : A →ₐ[ℝ] B) : Differential A B := ⟨π,0,fun _ _ => by simp⟩

theorem throughTensor (h : ∀ a, e.project (p.project a) = d.project a) (z : A ⊗[ℝ] E) :
    e.project.toLinearMap.rTensor _ (p.project.toLinearMap.rTensor _ z) =
      d.project.toLinearMap.rTensor _ z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => simp only [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,h]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

theorem throughMap (h : ∀ a, e.project (p.project a) = d.project a)
    (L : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E) :
    e.lowerMap (p.lowerMap L) = d.lowerMap L := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rw [lowerMap_tmul,lowerMap_tmul,one_smul,p.throughTensor e d h,lowerMap_tmul]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem triangle {L : (A ⊗[ℝ] H) →ₗ[A] A ⊗[ℝ] E}
    {M : (B ⊗[ℝ] H) →ₗ[B] B ⊗[ℝ] E} {N : (C ⊗[ℝ] H) →ₗ[C] C ⊗[ℝ] E}
    (h : ∀ a, e.project (p.project a) = d.project a)
    (hp : p.lowerMap L = M) (hd : d.lowerMap L = N) :
    N = e.lowerMap M := by rw [← hp,← hd,p.throughMap e d h]

end UniqueCFT.Report.Arc.Differential
end
