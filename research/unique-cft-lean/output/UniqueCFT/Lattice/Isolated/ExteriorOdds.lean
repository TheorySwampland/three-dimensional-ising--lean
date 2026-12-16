module

public import UniqueCFT.Lattice.Isolated.GeometricHeight
public import UniqueCFT.Lattice.Mixing.Background
public import UniqueCFT.Lattice.ExternalField.Critical
public import UniqueCFT.Lattice.ExternalField.LocalField
import Mathlib.Tactic.Linarith

/-!
# Exterior odds arbitrarily close to one

A single dilation ratio works uniformly over real background fields,
the containing box and all spin patterns. When the distant label has
two parts, its logarithmic costs add.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid Record Mixing

variable {n : ℕ} {S T V : Finset ↥(box n)} {C δ : ℝ}

theorem odds_reverse (h : BackgroundBound S T C) : BackgroundBound T S C := by
  refine ⟨h.1,?_⟩
  intro g x y z w
  simpa only [blockWeight_swap (boxJ n) g S T] using (h.2 g).transpose x y z w

theorem odds_union (hs : BackgroundBound S V (Real.exp δ))
    (ht : BackgroundBound T V (Real.exp δ)) (hd : Disjoint (S ∪ T) V) :
    BackgroundBound (S ∪ T) V (Real.exp (δ+δ)) := by
  let P : Bool → Finset ↥(box n) := fun b => if b then S else T
  have hp : ∀ i ∈ Finset.univ, P i ⊆ S ∪ T := by
    intro i _
    cases i
    · exact Finset.subset_union_right
    exact Finset.subset_union_left
  have hc : ∀ i ∈ Finset.univ, BackgroundBound (P i) V (Real.exp δ) := by
    intro i _
    cases i
    · exact ht
    exact hs
  have hu : ∀ x ∈ S ∪ T, ∃ i ∈ Finset.univ, x ∈ P i := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨true,Finset.mem_univ _,h⟩
    exact ⟨false,Finset.mem_univ _,h⟩
  simpa only [Fintype.sum_bool] using
    BackgroundBound.of_log_cover hd Finset.univ P (fun _ => δ) hp hu hc

def SmallOdds (d : ℕ) (δ : ℝ) : Prop :=
  ∀ {n : ℕ} (o : Site) (r : ℕ), 0 < r → ∀ S T : Finset ↥(box n),
    (∀ i ∈ S, latticeRadius (i.val-o) ≤ r) → (∀ j ∈ T, d*r ≤ latticeRadius (j.val-o)) →
      BackgroundBound S T (Real.exp δ)

theorem exists_small_odds (ν : CriticalState) (hδ : 0 < δ) :
    ∃ d : ℕ, 2 ≤ d ∧ SmallOdds d δ := by
  obtain ⟨b,C,hb,_,h⟩ := exists_exterior_crossRatio ν
  obtain ⟨a,_,he⟩ := exists_density_cost_le_half ν (C / δ)
  refine ⟨max a b,hb.trans (le_max_right _ _),?_⟩
  intro n o r hr S T hS hT
  have hv := he r _ hr (Nat.mul_le_mul_right r (le_max_left a b))
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hv
  refine ⟨Real.one_le_exp_iff.mpr hδ.le,fun g => ?_⟩
  exact (h (box n) o r _ hr (Nat.mul_le_mul_right r (le_max_right a b))
    S T hS hT g).mono (blockWeight_nonneg _ _ _ _)
    (by linarith only [hv,hδ,Real.add_one_le_exp δ])

namespace GeometricHeight

variable (G : GeometricHeight)

theorem odds (h : SmallOdds G.ratio δ) (j : ℕ)
    (hS : ∀ i ∈ S, G.height i.val ≤ j) (hT : ∀ i ∈ T, j + 1 < G.height i.val) :
    BackgroundBound S T (Real.exp δ) := by
  apply h (planeEmbed G.center) _ (G.radius_pos j)
  · exact fun i hi => (G.height_iff _ _).mp (hS i hi)
  intro i hi
  rw [← G.radius_succ]
  exact (G.high (hT i hi)).le

end GeometricHeight
end UniqueCFT.Isolated
end
