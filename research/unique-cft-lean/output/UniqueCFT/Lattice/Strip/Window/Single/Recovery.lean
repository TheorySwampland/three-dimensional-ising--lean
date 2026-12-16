module

public import UniqueCFT.Lattice.Strip.Window.Single.Strong
public import UniqueCFT.Lattice.Strip.Window.GermReadMargin

/-! Strong recovery of a local insertion and its adjoint under arbitrary
further cofinal extraction. Both use the same finite matrix sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open ContinuousLinearMap

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} {U : Set ℂ} {x : Plane μ →L[ℝ] Plane μ}

theorem contains_of_germ (h : Germ.Contains a S U) : Contains r S U :=
  fun u hu => h.interior r.limit.1 u (subset_closure.trans hu)

theorem strong_closure_comp {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts (a ∘ k) V) (hwin : Germ.Contains (a ∘ k) S U)
    (h : FiniteClosure r U x) :
    ∃ X, (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ Approximates (r.comp hk) hs hV X x :=
  strong_closure (r.comp hk) hs hV (contains_of_germ _ hwin) (FiniteClosure.comp r hk h)

variable (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)

theorem vacuum_recovery (hwin : Germ.Contains a S U) (h : FiniteClosure r U x) :
    ∃ X, (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ Approximates r hs hV X x ∧
      Tendsto (fun n => observe r n (V n) (act ν (hs n) (X n) (fun _ => 1))) atTop
        (𝓝 (embed μ (x (one μ)))) ∧
      Tendsto (fun n => observe r n (V n) (act ν (hs n) (X n)ᵀ (fun _ => 1))) atTop
        (𝓝 (embed μ (adjoint x (one μ)))) := by
  obtain ⟨X, hX, ha⟩ := strong_closure r hs hV (contains_of_germ r hwin) h
  exact ⟨X, hX, ha, vacuum_limit r hs hV ha, vacuum_limit r hs hV ha.transpose⟩


end Single

end UniqueCFT.StripWindow
end
