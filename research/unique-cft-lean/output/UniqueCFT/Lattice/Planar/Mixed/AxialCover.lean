module

public import UniqueCFT.Lattice.Planar.Mixed.AxialComparison

/-! The two local geometric inputs for a finite interface cover.
Special points may use arbitrarily small charts of the original
domain. Ordinary points keep one probe radius as the earlier smooth
changes tend to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow Metric Filter
open scoped Topology

def MarkedChart (allowed : ℝ → Prop) (U W V : Set ℂ) (q : ℂ) : Prop :=
  ∃ l κ e, InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧
    ∀ ε : ℝ, 0 < ε → ∃ l' ∈ Ioc 0 (min ε l), ∃ ρ > 0,
      AxialComparison allowed U W V q e (l'/8) ((min κ 1)/4) ρ

def OrdinaryChart (allowed : ℝ → Prop) (U W V : Set ℂ) (q : ℂ) : Prop :=
  ∃ l κ e, InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧ Disjoint (ball q l) W ∧
    ∃ ρ > 0, ∀ c : Cutoff, ∀ᶠ t : ℝ in 𝓝[>] 0,
      AxialComparison allowed (grow U V (c.width t)) W (rest U V (c.width t))
        q e (l/8) ((min κ 1)/4) ρ

structure AxialCover (allowed : ℝ → Prop) (U W V : Set ℂ) (F : Finset ℂ) : Prop where
  marks : (F : Set ℂ) ⊆ closure U ∩ closure V
  first : ∀ q ∈ F, MarkedChart allowed U W V q
  other : ∀ q ∈ closure U ∩ closure V, q ∉ F → OrdinaryChart allowed U W V q

theorem AxialCover.conical {allowed : ℝ → Prop} {U W V : Set ℂ} {F : Finset ℂ}
    (h : AxialCover allowed U W V F) : Conical U V := by
  intro q hq
  by_cases hq' : q ∈ F
  · obtain ⟨l,κ,e,hu,_⟩ := h.first q hq'
    exact ⟨l,κ,e,hu⟩
  obtain ⟨l,κ,e,hu,_⟩ := h.other q hq hq'
  exact ⟨l,κ,e,hu⟩

end UniqueCFT.Entropy.Planar.PlanePartition
end
