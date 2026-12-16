module

public import UniqueCFT.Conformal.Diamond.Modular

/-! Extension of the weak bracket in the joint energy and modular graph.
The field uses the energy component only. The modular generator is
paired with field values, never applied to them. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- A field is Lipschitz for the energy graph norm on the working
domain. For a linear field this is the usual linear energy estimate. -/
def EnergyBound (D : Set E) (H A : E → E) : Prop :=
  ∃ C : ℝ, ∀ u ∈ D, ∀ v ∈ D, ‖A u - A v‖ ≤ C * (‖u-v‖ + ‖H u - H v‖)

variable {D : Set E} {H A B : E → E} {η ξ : E}

theorem EnergyBound.tendsto (h : EnergyBound D H A) {x : ℕ → E}
    (hξ : ξ ∈ D) (hx : ∀ j, x j ∈ D) (ht : Tendsto x atTop (𝓝 ξ))
    (hh : Tendsto (fun j => H (x j)) atTop (𝓝 (H ξ))) :
    Tendsto (fun j => A (x j)) atTop (𝓝 (A ξ)) := by
  obtain ⟨C, hc⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht hh ⊢
  have hu := (ht.add hh).const_mul C
  rw [add_zero, mul_zero] at hu
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => hc _ (hx j) _ hξ) hu

variable [InnerProductSpace ℂ E]

/-- Approximation by commutant vectors in the graph of (J,H).
Approximants and target all lie in the field energy domain D. -/
def ModularAction.GraphApprox (M : ModularAction E) (H : E → E) (D : Set E) (ξ : E) : Prop :=
  ξ ∈ D ∧ ∃ x : ℕ → E, (∀ n, M.Core (x n) ∧ x n ∈ D) ∧
    Tendsto x atTop (𝓝 ξ) ∧ Tendsto (fun n => M.J (x n)) atTop (𝓝 (M.J ξ)) ∧
      Tendsto (fun n => H (x n)) atTop (𝓝 (H ξ))

variable {M : ModularAction E}

/-- Extension from commutant vectors to the joint graph closure. -/
theorem weakBracket_of_graph (ha : EnergyBound D H A) (hb : EnergyBound D H B)
    (hc : ∀ u v, M.Core u → u ∈ D → M.Core v → v ∈ D → WeakBracket M.J A B u v)
    (hη : M.GraphApprox H D η) (hξ : M.GraphApprox H D ξ) :
    WeakBracket M.J A B η ξ := by
  obtain ⟨hη, y, hy, hy₀, hyJ, hyH⟩ := hη
  obtain ⟨hξ, x, hx, hx₀, hxJ, hxH⟩ := hξ
  have hl := hy₀.inner (𝕜 := ℂ) (hb.tendsto hξ (fun j => (hx j).2) hx₀ hxH)
  have hr := (hyJ.inner (𝕜 := ℂ) (ha.tendsto hξ (fun j => (hx j).2) hx₀ hxH)).neg.sub
    ((ha.tendsto hη (fun j => (hy j).2) hy₀ hyH).inner (𝕜 := ℂ) hxJ)
  exact tendsto_nhds_unique hl (hr.congr fun j =>
    (hc _ _ (hy j).1 (hy j).2 (hx j).1 (hx j).2).symm)

/-- Energy bounds, joint graph approximation and a single vacuum
derivative suffice for the local weak bracket. -/
theorem ModularAction.weakBracket_of_vacuum (ha : M.Commutes A) (hb : M.Commutes B)
    (hs : M.Symmetric A) (hea : EnergyBound D H A) (heb : EnergyBound D H B)
    (hd : HasDerivAt (fun t => M.V t (A M.Ω)) (B M.Ω) 0)
    (hη : M.GraphApprox H D η) (hξ : M.GraphApprox H D ξ) :
    WeakBracket M.J A B η ξ :=
  weakBracket_of_graph hea heb (fun _ _ hu _ hv _ => weakBracket ha hb hs hd hu hv) hη hξ

end UniqueCFT.Diamond
end
