module

public import UniqueCFT.Analysis.Rigidity.Ward.Step
public import UniqueCFT.Lattice.Report.Arc.JetOperator
import Mathlib.Tactic.Abel

/-! A pointwise commutator tested against every real linear form
suffices for the continuous one-leg identity. Finite dimension is
used only in recovering convergence from those coordinate tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Rigidity.Ward Filter
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem tendsto_coordinate {v : ℕ → F} {y : F}
    (h : ∀ l : F →ₗ[ℝ] ℝ, Tendsto (fun j => l (v j)) atTop (𝓝 (l y))) :
    Tendsto v atTop (𝓝 y) := by
  let b := Module.finBasis ℝ F
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (h (b.coord i)).smul_const (b i)
  change Tendsto (fun j => ∑ i, b.repr (v j) i • b i) atTop
    (𝓝 (∑ i, b.repr y i • b i)) at ht
  simpa only [b.sum_repr] using ht

variable [CompleteSpace E] [CompleteSpace F] {τ : ℝ} {m : ℕ}
  {U : E →L[ℝ] E} {V : F →L[ℝ] F} {P : ℕ → F →L[ℝ] F} {p δ : E →L[ℝ] F}
  {Γ S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}

theorem generator_leg (ht : τ ≠ 0) (hU : (U-1)^m = 0) (hV : (V-1)^m = 0)
    (hp : ∀ x, p (U x) = V (p x))
    (h : Flux (generator τ m V) J S)
    (hP : ∀ x, Tendsto (fun k : ℕ => P k x - J (k*τ) x) atTop (𝓝 (Γ x)))
    (hc : ∀ x, ∀ l : F →ₗ[ℝ] ℝ,
      Tendsto (fun k : ℕ => l (V (P (k+1) (p x)) - P k (V (p x)))) atTop
        (𝓝 (l (δ (U x) - V (δ x))))) :
    (∀ x, p (generator τ m U x) = generator τ m V (p x)) ∧
    (∀ x, (δ + Γ.comp p) (generator τ m U x) =
      generator τ m V ((δ + Γ.comp p) x) + S (p x)) ∧
    ∀ t x, twist (generator τ m U) (generator τ m V) (δ + Γ.comp p) t x =
      (δ + Γ.comp p) x + J t (p x) := by
  have ha := generator_intertwine τ m hp
  obtain ⟨he,hw⟩ := one_leg (δ := δ) (P := P) ht
    (generator_nilpotent hU) (generator_nilpotent hV) ha h hP (by
      intro x
      rw [generator_step ht hU,generator_step ht hV]
      exact tendsto_coordinate (hc x))
  refine ⟨ha,fun x => ?_,hw⟩
  simp only [add_apply,ContinuousLinearMap.comp_apply,ha,map_add]
  rw [←sub_add_cancel (δ (generator τ m U x)) (generator τ m V (δ x)),he]
  abel

end UniqueCFT.Report.Arc
end
