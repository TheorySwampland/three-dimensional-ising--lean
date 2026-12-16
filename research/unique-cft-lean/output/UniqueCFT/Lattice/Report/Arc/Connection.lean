module

public import UniqueCFT.Lattice.Report.Arc.Operator
public import UniqueCFT.Lattice.Report.Arc.Balance
import Mathlib.Tactic.Abel

/-! A finite insertion at the marked slot. Only the coefficient
derivative differentiates a matrix acting on the slot to the right. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] (D : Differential A B)

abbrev Mark (A H : Type) [CommRing A] [Algebra ℝ A] [AddCommGroup H] [Module ℝ H] :=
  A ⊗[ℝ] H

variable {K : Type} [AddCommGroup K] [Module ℝ K]

theorem Differential.lower_sub (F G : Mark A H →ₗ[A] Mark A K) :
    D.lowerMap (F-G) = D.lowerMap F - D.lowerMap G := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b u => simp only [Differential.lowerMap_tmul,LinearMap.sub_apply,map_sub,smul_sub]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

theorem Differential.dot_sub (F G : Mark A H →ₗ[A] Mark A K) :
    D.dotMap (F-G) = D.dotMap F - D.dotMap G := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b u => simp only [Differential.dotMap_tmul,LinearMap.sub_apply,map_sub,smul_sub]
  | add x y hx hy => rw [map_add,hx,hy,map_add]

def covariant (M : Mark A H →ₗ[A] Local A Y) (V : Local B Y) (χ : Site →₀ ℝ) :
    Mark B H →ₗ[B] Local B Y :=
  D.dotMap M + ((prod B Y).flip (insertions V χ)).comp (D.lowerMap M)

def connection (L : Local B Y →ₗ[B] Mark B H) (M : Mark A H →ₗ[A] Local A Y)
    (V : Local B Y) (χ : Site →₀ ℝ) : Module.End B (Mark B H) :=
  L.comp (covariant D M V χ)

variable (L : Local B Y →ₗ[B] Mark B H) (M N : Mark A H →ₗ[A] Local A Y)
    (C : Module.End A (Mark A H)) (V : Local B Y) (χ : Site →₀ ℝ)

theorem covariant_apply (v : Mark B H) :
    covariant D M V χ v = D.dotMap M v + prod B Y (D.lowerMap M v) (insertions V χ) := rfl

theorem covariant_pure (v : H) :
    covariant D M V χ ((1:B) ⊗ₜ[ℝ] v) =
      D.dot.rTensor _ (M (1 ⊗ₜ[ℝ] v)) +
        prod B Y (D.project.toLinearMap.rTensor _ (M (1 ⊗ₜ[ℝ] v))) (insertions V χ) := by
  rw [covariant_apply,Differential.lowerMap_tmul,Differential.dotMap_tmul,one_smul,one_smul]

theorem connection_apply (v : Mark B H) :
    connection D L M V χ v =
      L (D.dotMap M v) + weigh χ
        (fun z => L (prod B Y (D.lowerMap M v) (shiftA B Y z V))) := by
  rw [connection,LinearMap.comp_apply,covariant_apply,map_add,prod_insertions,weigh_linear]

theorem connection_sub :
    connection D L (M-N) V χ = connection D L M V χ - connection D L N V χ := by
  apply LinearMap.ext
  intro v
  simp only [connection,LinearMap.comp_apply,covariant_apply,D.dot_sub,D.lower_sub,
    LinearMap.sub_apply,map_sub,map_add]
  abel

theorem connection_comp (hm : ∀ x, L (D.lowerMap M x) = x) :
    connection D L (M.comp C) V χ =
      connection D L M V χ * D.lowerMap C + D.dotMap C := by
  apply LinearMap.ext
  intro v
  simp only [connection,LinearMap.comp_apply,covariant_apply,D.dot_comp,D.lower_comp,
    LinearMap.add_apply,mul_apply_eq_comp,map_add,hm]
  abel

theorem commutator_identity (hm : ∀ x, L (D.lowerMap M x) = x)
    (R : Module.End A (Local A Y)) (ζ : Site →₀ ℝ) :
    D.lowerMap C * connection D L M V ζ - connection D L M V χ * D.lowerMap C =
      D.dotMap C + connection D L (R.comp M - M.comp C) V χ -
        (connection D L (R.comp M) V χ - D.lowerMap C * connection D L M V ζ) := by
  rw [connection_sub,connection_comp D L M C V χ hm]
  abel

end UniqueCFT.Report.Arc
end
