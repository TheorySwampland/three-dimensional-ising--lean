module

public import UniqueCFT.Lattice.Record.OneShell
public import UniqueCFT.Lattice.Record.Separated
public import UniqueCFT.Entropy.PlaneRecordRestriction
import UniqueCFT.Lattice.ExternalField.Separated

/-!
# From distant spin records to information gain

The classical patch remains exactly the measured set. Only the quantum
endpoint is enlarged to apply the one-shell representation. Its size
does not enter either the product domination or the matrix test estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {k S : Finset PlaneSite}

/-- A common classical error for any label outside the distance R
neighborhood of the measured patch. -/
def VariationAt (hk : k ⊆ planeBox n) (p : Pattern k) (hS : S ⊆ planeBox n)
    (R : ℕ) (ε : ℝ) : Prop :=
  ∀ T : Finset ↥(box n), (∀ i ∈ planeBlock hS, ∀ j ∈ T, R ≤ latticeRadius (j.val - i.val)) →
    EventVariation (boxJ n) 0 (planeBlock hk) (planeBlockPattern hk p) (planeBlock hS) T ε

theorem exists_reading_bound (ν : CriticalState) (d : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {n : ℕ} {k S : Finset PlaneSite} (P : OneShell n k S) (p : Pattern k)
        (o : Site), b ≤ P.scale →
      (∀ s ∈ S, latticeRadius (planeEmbed s - o) ≤ d * P.scale) →
      ∀ ε : ℝ, VariationAt P.pins p P.layout.right_sub P.scale ε →
      let ρ := readRight (finiteJoint (planePinnedLaw P.pins p) (planeBox n \ k) P.layout.disjoint)
      ∀ X, |((ρ - product ρ) * X).trace| ≤ C ^ 2 * ε * ‖X‖ := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν (d + 2) (by omega)
  refine ⟨b, C, hb, hC, ?_⟩
  intro n k S P p o hr hs ε hε
  exact P.layout.readRight_test p P.upper_shell P.cut
    ⟨hC, h _ o _ hr _ _ (P.shell_bounded hs) P.shell_distance⟩
    (hε P.records P.records_distance)

/-- Uniform quarter-power entropy modulus from a classical L¹ bound.
The geometry only involves the measured set and the observed endpoint. -/
theorem exists_gain_bound (ν : CriticalState) (d : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ {n : ℕ} {k S U : Finset PlaneSite} (hk : k ⊆ planeBox n) (p : Pattern k)
        (o : Site) (R : ℕ), b ≤ R →
      ∀ (hS : S ⊆ planeBox n \ k), U ⊆ planeBox n \ k →
      (∀ s ∈ S, latticeRadius (planeEmbed s - o) ≤ d * R) →
      (∀ s ∈ S, ∀ u ∈ U, 7 * R ≤ latticeRadius (planeEmbed u - planeEmbed s)) →
      ∀ ε : ℝ, 0 ≤ ε → VariationAt hk p (hS.trans Finset.sdiff_subset) R ε →
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_reading_bound ν d
  obtain ⟨b', D, _, hD, hw⟩ := exists_separated_productBound ν d
  refine ⟨max b b', (5 + 2 * Real.sqrt D + D / 4) * (C ^ 2) ^ (1 / 4 : ℝ),
    hb.trans (le_max_left _ _), by positivity, ?_⟩
  intro n k S U hk p o R hR hS hU hs hsu ε hε hvar
  obtain ⟨hr, hr'⟩ := max_le_iff.mp hR
  have hR' : 0 < R := hb.trans hr
  let P : OneShell n k S := ⟨hk, hS, R, hR'⟩
  have hu : U ⊆ P.far := by
    intro u hm
    have hd : 7 * R ≤ P.height (planeEmbed u) :=
      Height.le_distance _ fun s hs' => hsu s hs' u hm
    exact Finset.mem_filter.mpr ⟨hU hm, (by omega : 3 * R ≤ 7 * R).trans hd⟩
  have hprod := (hw n k hk p o R hr' S U hS hU hs hsu
    (P.layout.disjoint.mono_left hu).symm).finiteJoint_swap
  refine (gain_le_of_readRight_close _ _ P.layout.disjoint hu
    (Finset.union_subset P.layout.left P.layout.right) hprod
    (mul_nonneg (sq_nonneg C) hε) (h P p o hr hs ε hvar)).trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg C) hε, mul_assoc]

end UniqueCFT.Record
end
