module

public import StressTensor.Conservation.Order

/-! Exchange the two leading stress insertions in a separated mixed
moment, carrying their polarizations along with the positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {u q : Point 2}

theorem cons_swap {E : Type*} (a b : E) (w : Fin k → E) :
    (Fin.cons a (Fin.cons b w) : Fin (k + 2) → E) ∘ Equiv.swap 0 (Fin.succ 0) =
      Fin.cons b (Fin.cons a w) := by
  funext i
  rw [Function.comp_apply]
  cases i using Fin.cases with
  | zero => rw [Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
  | succ i =>
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
    | succ i =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (mt Fin.succ_inj.mp (Fin.succ_ne_zero i))]
      simp only [Fin.cons_succ]

theorem separated_swap (hs : IsSeparated (Fin.cons u (Fin.cons q x)) y) :
    IsSeparated (Fin.cons q (Fin.cons u x)) y := by
  have h := Conservation.separated_reindex hs (Equiv.swap 0 (Fin.succ 0)) (Equiv.refl _)
  rw [cons_swap] at h
  exact h

theorem kernel_swap (hl : HasSeparatedLimit ν z ℓ K)
    (hs : IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (H B : Tensor) (A : Fin k → Tensor) :
    K (k + 2) m (Fin.cons u (Fin.cons q x)) y (Fin.cons H (Fin.cons B A)) =
      K (k + 2) m (Fin.cons q (Fin.cons u x)) y (Fin.cons B (Fin.cons H A)) := by
  have h := Conservation.kernel_reindex hl hs (Fin.cons H (Fin.cons B A))
    (Equiv.swap 0 (Fin.succ 0)) (Equiv.refl _)
  rw [cons_swap, cons_swap] at h
  exact h.symm

end StressTensor.IsingIII.WardCharge
end
