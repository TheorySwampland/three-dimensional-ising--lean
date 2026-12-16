module

public import UniqueCFT.Lattice.PlaneRecordLoss
public import UniqueCFT.Entropy.PlaneMixed
public import UniqueCFT.Lattice.Record.Tube
import Mathlib.Tactic.Linarith

/-!
# Deleting a common record with a classical second endpoint

The classical endpoint B may be read before or after the thin region E.
The change in information is the difference of two nonnegative gains,
one of which has B included among the prior pins. A bound uniform over
the prior pins therefore applies with exactly the same constant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Filter
open QFTModel.Ising3D (CriticalState)

variable (ν : CriticalState) {Z E A B : Finset PlaneSite}

theorem planeProfile_abs_gain_drop_le_of_gain (hZE : Disjoint Z E)
    (hA : Disjoint (Z ∪ E) A) (hB : Disjoint (Z ∪ E) B) (hab : Disjoint A B)
    {D : ℝ} (h : ∀ᶠ n in atTop, ∀ {k : Finset PlaneSite} (hk : k ⊆ planeBox n)
      (p : Pattern k), E ⊆ planeBox n \ k → A ⊆ planeBox n \ k →
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) E A ≤ D) :
    |(Pinned.regionProfile (planeLaw ν) (Z ∪ E) A -
      Pinned.regionProfile (planeLaw ν) (Z ∪ E ∪ B) A) -
      (Pinned.regionProfile (planeLaw ν) Z A - Pinned.regionProfile (planeLaw ν) (Z ∪ B) A)| ≤
      D := by
  have hbranch {k : Finset PlaneSite} (he : Disjoint k E) (ha : Disjoint (k ∪ E) A) :
      Pinned.regionProfile (planeLaw ν) k A -
        Pinned.regionProfile (planeLaw ν) (k ∪ E) A ≤ D := by
    apply planeProfile_drop_le_of_gain ν he ha
    filter_upwards [h, tendsto_planeBox.eventually (eventually_ge_atTop E),
      tendsto_planeBox.eventually (eventually_ge_atTop A)] with n hn hnE hnA
    exact fun hk p => hn hk p (Finset.subset_sdiff.mpr ⟨hnE, he.symm⟩)
      (Finset.subset_sdiff.mpr ⟨hnA, (ha.mono_left Finset.subset_union_left).symm⟩)
  have hbe : Disjoint (Z ∪ B) E := Finset.disjoint_union_left.mpr
    ⟨hZE, (hB.mono_left Finset.subset_union_right).symm⟩
  have hba : Disjoint (Z ∪ B ∪ E) A := by
    rw [show Z ∪ B ∪ E = Z ∪ E ∪ B by ac_rfl]
    exact Finset.disjoint_union_left.mpr ⟨hA, hab.symm⟩
  rw [show Z ∪ E ∪ B = Z ∪ B ∪ E by ac_rfl, abs_le]
  constructor
  · linarith only [hbranch hZE hA, planeProfile_drop_nonneg ν hbe hba]
  · linarith only [hbranch hbe hba, planeProfile_drop_nonneg ν hZE hA]

namespace Record

open Narrow

variable {L D η C β a δ u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ}

theorem TubeGain.abs_gain_drop (hg : TubeGain L D η C β)
    (hZE : Disjoint Z E) (hA : Disjoint (Z ∪ E) A) (hB : Disjoint (Z ∪ E) B)
    (hab : Disjoint A B) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η)
    (hγ : BoundedVariationOn γ (Set.Icc u v)) (hl : (eVariationOn γ (Set.Icc u v)).toReal ≤ L)
    (ht : ∀ i ∈ E, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ j ∈ A, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    |(Pinned.regionProfile (planeLaw ν) (Z ∪ E) A -
      Pinned.regionProfile (planeLaw ν) (Z ∪ E ∪ B) A) -
      (Pinned.regionProfile (planeLaw ν) Z A - Pinned.regionProfile (planeLaw ν) (Z ∪ B) A)| ≤
      C * (δ + a) ^ β :=
  planeProfile_abs_gain_drop_le_of_gain ν hZE hA hB hab
    (Eventually.of_forall fun _ _ hk p he hu => hg hk p he hu ha hδ hs hγ hl ht hfar)

end Record
end UniqueCFT
end
