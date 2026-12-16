module

public import UniqueCFT.Lattice.Record.Tube
public import UniqueCFT.Lattice.PlaneRecordLoss

/-!
# Deleting a narrow common record on the critical plane

First apply the bound pointwise in a pinned free box. For fixed
observations the finite-volume comparison then passes to the actual
critical plane law. In particular no limiting conditional state needs
to be selected separately for each pattern.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Filter Entropy Narrow
open QFTModel.Ising3D (CriticalState)

variable {L D η C β a δ u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ}
    {k S U A B : Finset PlaneSite}

theorem TubeGain.eventual_gain (h : TubeGain L D η C β)
    (hkS : Disjoint k S) (hU : Disjoint (k ∪ S) U) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η)
    (hγ : BoundedVariationOn γ (Set.Icc u v)) (hl : (eVariationOn γ (Set.Icc u v)).toReal ≤ L)
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ j ∈ U, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    ∀ᶠ n in atTop, ∀ (hk : k ⊆ planeBox n) (p : Pattern k),
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * (δ + a) ^ β := by
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop S),
    tendsto_planeBox.eventually (eventually_ge_atTop U)] with n hSn hUn
  intro hk p
  exact h hk p (Finset.subset_sdiff.mpr ⟨hSn, hkS.symm⟩) (Finset.subset_sdiff.mpr
    ⟨hUn, (hU.mono_left Finset.subset_union_left).symm⟩) ha hδ hs hγ hl ht hfar

theorem TubeGain.profile_drop (h : TubeGain L D η C β) (ν : CriticalState)
    (hkS : Disjoint k S) (hU : Disjoint (k ∪ S) U) (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η)
    (hγ : BoundedVariationOn γ (Set.Icc u v)) (hl : (eVariationOn γ (Set.Icc u v)).toReal ≤ L)
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ j ∈ U, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    Pinned.regionProfile (planeLaw ν) k U - Pinned.regionProfile (planeLaw ν) (k ∪ S) U ≤
      C * (δ + a) ^ β :=
  planeProfile_drop_le_of_gain ν hkS hU (h.eventual_gain hkS hU ha hδ hs hγ hl ht hfar)

/-- Only the distance from the deleted record to the two endpoints enters
the error. The remaining common record can touch both endpoints. -/
theorem TubeGain.abs_info_drop (h : TubeGain L D η C β) (ν : CriticalState)
    (hkS : Disjoint k S) (hA : Disjoint (k ∪ S) A) (hB : Disjoint (k ∪ S) B)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η)
    (hγ : BoundedVariationOn γ (Set.Icc u v)) (hl : (eVariationOn γ (Set.Icc u v)).toReal ≤ L)
    (ht : ∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i))
    (hfar : ∀ j ∈ A ∪ B, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) :
    |Partition.info (Pinned.regionProfile (planeLaw ν)) (k ∪ S) A B -
      Partition.info (Pinned.regionProfile (planeLaw ν)) k A B| ≤ C * (δ + a) ^ β :=
  planeProfile_abs_info_drop_le_of_gain ν hkS hA hB
    (h.eventual_gain hkS (Finset.disjoint_union_right.mpr ⟨hA,hB⟩)
      ha hδ hs hγ hl ht hfar)

theorem exists_tube_info_drop (ν : CriticalState) :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 3 / 4 ∧ ∀ L D : ℝ, 0 ≤ L → 0 < D →
      ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {k S A B : Finset PlaneSite}, Disjoint k S → Disjoint (k ∪ S) A → Disjoint (k ∪ S) B →
      ∀ {a δ u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ},
      0 < a → 0 ≤ δ → δ + a ≤ η →
      BoundedVariationOn γ (Set.Icc u v) → (eVariationOn γ (Set.Icc u v)).toReal ≤ L →
      (∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i)) →
      (∀ j ∈ A ∪ B, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) →
      |Partition.info (Pinned.regionProfile (planeLaw ν)) (k ∪ S) A B -
        Partition.info (Pinned.regionProfile (planeLaw ν)) k A B| ≤
        C * (δ + a) ^ ((2 * α - 1) / 8) := by
  obtain ⟨α, hα, hα', h⟩ := exists_tube_gain ν
  refine ⟨α, hα, hα', fun L D hL hD => ?_⟩
  obtain ⟨η, C, hη, hC, hgain⟩ := h L D hL hD
  refine ⟨η, C, hη, hC, ?_⟩
  intro k S A B hd hA hB a δ u v γ ω ha hδ hs hγ hl ht hf
  exact hgain.abs_info_drop ν hd hA hB ha hδ hs hγ hl ht hf

end UniqueCFT.Record
end
