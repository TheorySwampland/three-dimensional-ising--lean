module

public import UniqueCFT.Lattice.ExternalField.ContractLaw
public import UniqueCFT.Lattice.ExternalField.SurfaceEstimate
public import UniqueCFT.Lattice.Erasure.Coupling
import Mathlib.Tactic.Positivity

/-!
# From a band cost to FK cluster hits

Wire the inner surface to a single vertex. The root-cluster reversal
coupling simultaneously bounds all patch disagreements by FK hit
probabilities under the two opposite conditions at this vertex.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open IsingI.BoxHit (density)
open Erasure

/-- The graph with the inner surface contracted onto `none`. -/
abbrev bandGraph (D : Finset Site) (o : Site) (r : ℕ) :=
  contractGraph (graph D) (surface D o r)

/-- Terminal-cluster hit under the two opposite boundary conditions. -/
def bandHit (D : Finset Site) (o : Site) (r : ℕ) (g : ↥D → ℝ) (J : Finset ↥D) : ℝ :=
  opposite (coupling (bandGraph D o r)) (contractField (surface D o r) g) none
    (hit (bandGraph D o r) none (J.image (contractVertex (surface D o r))))

theorem exists_surfaceCoupling_hit (D : Finset Site) (o : Site) (r t : ℕ) (g : ↥D → ℝ) :
    ∃ π, SurfaceCoupling o r t g π ∧ ∀ P : Finset ↥D,
      patchDisagreement π P ≤ bandHit D o r g P := by
  obtain ⟨π, hπ, hh⟩ := exists_patch_coupling (bandGraph D o r)
    (contractField (surface D o r) g) none (contractVertex (surface D o r)) (surface D o t)
  unfold bandGraph at hπ
  rw [projectedLaw_contract, projectedLaw_contract] at hπ
  exact ⟨π, TableCoupling.change_fintype hπ, hh⟩

/-- Deterministic single-surface inequality in the actual finite graph.
Neither the external field nor the probabilities of endpoint events
enter the constant. -/
theorem exists_bandCost_le_hit (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (g : ↥D → ℝ) (r t R s : ℕ),
      r < t → 0 < s → b * s ≤ R - t → R ≤ k * (R - t) →
    ∀ P : Finset ↥D, SurfaceNet D o t s P →
      bandCost D o r R g ≤ C * Real.sqrt (density ν R / density ν s) *
        ∑ p ∈ P, bandHit D o r g (surfacePatch D o t s p) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_bandCost_le_net ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro D o g r t R s hr hs hw ha P hP
  obtain ⟨π, hπ, hhit⟩ := exists_surfaceCoupling_hit D o r t g
  exact (h D o g r t R s hr hs hw ha P hP π hπ).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hhit _) (by positivity))

end UniqueCFT.Mixing
end
