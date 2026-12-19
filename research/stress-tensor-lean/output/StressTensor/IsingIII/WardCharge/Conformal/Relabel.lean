module

public import StressTensor.IsingIII.WardCharge.Conformal.Basic
public import StressTensor.IsingIII.WardCharge.Swap
import Mathlib.GroupTheory.Perm.Fin

/-! Reindex separated spectators while keeping the conformal strain
in the first slot. Outside the window both integrands vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q t : Point 2} {g : Generator} {χ : RealTest}

private theorem cons_reindex {E : Type*} (a : E) (w : Fin k → E) (e : Equiv.Perm (Fin k)) :
    (Fin.cons a w : Fin (k + 1) → E) ∘ Equiv.Perm.decomposeFin.symm (0, e) =
      Fin.cons a (w ∘ e) := by
  funext i
  cases i using Fin.cases <;> simp

/-- The stress and magnetic spectators may be permuted independently.
Only configurations on the closed strain support need be separated. -/
theorem charge_reindex (hl : HasSeparatedLimit ν z ℓ K)
    (hs : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y)
    (A : Fin k → Tensor) (e : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) :
    charge K (x ∘ e) (y ∘ σ) (A ∘ e) g χ = charge K x y A g χ := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ tsupport (strainWindow g χ)
  · have h := Conservation.kernel_reindex hl (hs u hu) (Fin.cons (strainWindow g χ u) A)
      (Equiv.Perm.decomposeFin.symm (0, e)) σ
    rw [cons_reindex, cons_reindex] at h
    exact h
  have hz (a : Config 2 k) (b : Config 2 m) (C : Fin k → Tensor) :
      integrand K a b C g χ u = 0 :=
    (K (k + 1) m (Fin.cons u a) b).map_coord_zero 0
      (show strainWindow g χ u = 0 from image_eq_zero_of_notMem_tsupport hu)
  exact (hz _ _ _).trans (hz _ _ _).symm

/-- Exchange the fused and marked stresses without moving the window. -/
theorem charge_swap (hl : HasSeparatedLimit ν z ℓ K)
    (hs : ∀ u ∈ tsupport (strainWindow g χ),
      IsSeparated (Fin.cons u (Fin.cons q (Fin.cons t x))) y)
    (B D : Tensor) (A : Fin k → Tensor) :
    charge K (Fin.cons q (Fin.cons t x)) y (Fin.cons B (Fin.cons D A)) g χ =
      charge K (Fin.cons t (Fin.cons q x)) y (Fin.cons D (Fin.cons B A)) g χ := by
  have h := charge_reindex hl hs (Fin.cons B (Fin.cons D A))
    (Equiv.swap 0 (Fin.succ 0)) (Equiv.refl _)
  rw [cons_swap, cons_swap] at h
  exact h.symm

end StressTensor.IsingIII.WardCharge.Conformal
end
