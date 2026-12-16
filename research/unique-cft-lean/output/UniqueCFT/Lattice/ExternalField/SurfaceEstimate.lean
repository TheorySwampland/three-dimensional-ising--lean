module

public import UniqueCFT.Lattice.ExternalField.DisagreementBand
public import UniqueCFT.Lattice.ExternalField.SurfaceOverlap
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Applying the one-band estimate to surface nets

The number of patches on one surface grows quadratically. The total
number on a family of at most `K` such surfaces grows cubically.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (density)

variable {D : Finset Site} {o : Site} {s t K : ℕ} {P : Finset ↥D}

theorem SurfaceNet.card_le_quadratic (h : SurfaceNet D o t s P) (hK : 1 ≤ K)
    (ht : t ≤ K * s) : P.card ≤ 810 * K ^ 2 := by
  refine (h.card_le ht).trans ?_
  calc
    _ ≤ 54 * (5 * K) * (3 * K) := by gcongr <;> omega
    _ = _ := by ring

theorem surface_union_card {I : Finset ℕ} {A : ℕ → Finset ↥D}
    (h : ∀ t ∈ I, SurfaceNet D o t s (A t)) (hK : 1 ≤ K) (hc : I.card ≤ K)
    (ht : ∀ t ∈ I, t ≤ K * s) :
    (I.biUnion A).card ≤ 810 * K ^ 3 := by
  calc
    _ ≤ ∑ t ∈ I, (A t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ I, 810 * K ^ 2 :=
      Finset.sum_le_sum fun t hi => (h t hi).card_le_quadratic hK (ht t hi)
    _ = I.card * (810 * K ^ 2) := by simp
    _ ≤ K * (810 * K ^ 2) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- The one-band bound for arbitrary maximal separated nets on the
intermediate surface. The choice of a coupling remains free. -/
theorem exists_bandCost_le_net (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
    ∀ (D : Finset Site) (o : Site) (g : ↥D → ℝ) (r t R s : ℕ),
      r < t → 0 < s → b * s ≤ R - t → R ≤ k * (R - t) →
    ∀ P : Finset ↥D, SurfaceNet D o t s P → ∀ π, SurfaceCoupling o r t g π →
      bandCost D o r R g ≤ C * Real.sqrt (density ν R / density ν s) *
        ∑ p ∈ P, patchDisagreement π (surfacePatch D o t s p) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_bandCost_le_disagreement.{0} ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro D o g r t R s hr hs hw ha P hP π hπ
  refine h D o g r t R s hr hs hw ha P (surfacePatch D o t s)
    (fun _ _ => Finset.filter_subset _ _) ?_ ?_ π hπ
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hP.cover x hx
    exact ⟨p, hp, Finset.mem_filter.mpr ⟨hx, hxp⟩⟩
  · exact fun p hp => ⟨p.val, (mem_surface.mp (hP.subset hp)).le,
      fun _ hx => (Finset.mem_filter.mp hx).2⟩

end UniqueCFT.Mixing
end
