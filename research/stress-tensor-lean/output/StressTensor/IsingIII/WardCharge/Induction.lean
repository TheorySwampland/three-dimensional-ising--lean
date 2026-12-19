module

public import StressTensor.IsingIII.WardCharge.Spectator
public import StressTensor.IsingIII.WardCharge.Relabel

/-! Carry the charge of the marked stress through an arbitrary number
of exterior stress insertions, fusing only a spectator at each step. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

open DilationCharge

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C c : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The one-stress identity in every magnetic background propagates to
all mixed backgrounds. Swapping the next spectator to the front leaves
the marked stress and the dilation center unchanged in the induction. -/
theorem stress_induction (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0)
    (base : ∀ {n : ℕ} (p : Point 2) (y : Config 2 n),
      IsSeparated (Fin.cons p (Fin.elim0 : Config 2 0)) y →
      ∀ (χ : RealTest), IsCutoff χ p (Fin.elim0 : Config 2 0) y →
      ∀ B : Tensor, charge T.kernel (Fin.cons p (Fin.elim0 : Config 2 0)) y
        (Fin.cons B Fin.elim0) χ p =
          3 * T.kernel 1 n (Fin.cons p Fin.elim0) y (Fin.cons B Fin.elim0))
    {k m : ℕ} {p : Point 2} {x : Config 2 k} {y : Config 2 m}
    (hs : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor) (B : Tensor)
    (χ : RealTest) (hχ : IsCutoff χ p x y) :
    charge T.kernel (Fin.cons p x) y (Fin.cons B A) χ p =
      3 * T.kernel (k + 1) m (Fin.cons p x) y (Fin.cons B A) := by
  induction k generalizing m with
  | zero =>
    have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
    have ha : A = Fin.elim0 := funext fun i => Fin.elim0 i
    subst x A
    exact base p y hs χ hχ B
  | succ k ih =>
    obtain ⟨q,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨D,A,rfl⟩ := Fin.exists_cons A
    have ht (i : Fin k) : (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 0 := hχ.2.2.1 i.succ
    have hy := constantNear_zero hχ.2.2.2
    have hw := separated_window hs ((constantNear_zero hχ.2.2.1).cons hχ.2.1) hy p
    rw [charge_swap hT.separatedLimit hw, kernel_swap hT.separatedLimit hs]
    refine add_spectator hT hU hc (separated_swap hs) hχ.1 (hχ.2.2.1 0)
      ((constantNear_zero ht).cons hχ.2.1) hy ?_ D
    intro a b hab ha hb
    refine ih hab A ⟨hχ.1, hχ.2.1, ht, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hb
      | succ j => exact hχ.2.2.2 j

end StressTensor.IsingIII.WardCharge
end
