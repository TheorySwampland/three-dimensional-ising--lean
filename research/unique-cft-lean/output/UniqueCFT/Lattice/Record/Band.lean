module

public import UniqueCFT.Lattice.Record.Loss
public import UniqueCFT.Lattice.Narrow.Family

/-!
# Deletion along a set covered by a finite-length curve

Only separation from the covered set is required. The connecting arcs
of a chosen covering curve may pass through the observed endpoints.
The sites in the deleted band may be an arbitrary subset of the common
record, varying with the mesh.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Filter Entropy Narrow
open QFTModel.Ising3D (CriticalState)
open scoped Topology

/-- A pointwise information estimate in finite pinned boxes. -/
def BandGain (Γ : Set ℂ) (D η C β : ℝ) : Prop :=
  ∀ {n : ℕ} {k S U : Finset PlaneSite} (hk : k ⊆ planeBox n) (p : Pattern k),
    S ⊆ planeBox n \ k → U ⊆ planeBox n \ k →
    ∀ {a δ : ℝ} {ω : Circle × ℂ},
    0 < a → 0 ≤ δ → δ + a ≤ η →
    (∀ i ∈ S, a • Sweep.position ω i ∈ Metric.thickening δ Γ) →
    (∀ j ∈ U, ∀ z ∈ Γ, D ≤ dist (a • Sweep.position ω j) z) →
    Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * (δ + a) ^ β

/-- The infinite-plane estimate for deleting S from the common record. -/
def BandLoss (ν : CriticalState) (Γ : Set ℂ) (D η C β : ℝ) : Prop :=
  ∀ {k S A B : Finset PlaneSite}, Disjoint k S → Disjoint (k ∪ S) A → Disjoint (k ∪ S) B →
    ∀ {a δ : ℝ} {ω : Circle × ℂ}, 0 < a → 0 ≤ δ → δ + a ≤ η →
    (∀ i ∈ S, a • Sweep.position ω i ∈ Metric.thickening δ Γ) →
    (∀ j ∈ A ∪ B, ∀ z ∈ Γ, D ≤ dist (a • Sweep.position ω j) z) →
    |Partition.info (Pinned.regionProfile (planeLaw ν)) (k ∪ S) A B -
      Partition.info (Pinned.regionProfile (planeLaw ν)) k A B| ≤ C * (δ + a) ^ β

variable {Γ : Set ℂ} {D η C β : ℝ}

theorem exists_band_gain (ν : CriticalState) (q : Power) (hΓ : CurveCover Γ) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ BandGain Γ D η C ((2 * q.α - 1) / 8) := by
  obtain ⟨γ, u, v, hγ, ht⟩ := hΓ.tubes
  obtain ⟨η, C, hη, hC, h⟩ := exists_tube_pair_gain_of_power ν q
    (ENNReal.toReal_nonneg (a := eVariationOn γ (Set.Icc u v))) hD
  refine ⟨min η (D / 2), C, by positivity, hC, ?_⟩
  intro n k S U hk p hS hU a δ ω ha hδ hs hi hj
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  exact h hk p hS hU ha hδ h₁ hγ le_rfl (fun i h => ht _ _ (hi i h))
    (fun i h j h' => tube_separation_of_set ha (by linarith only [ha,h₂]) (hi i h) (hj j h'))

theorem BandGain.eventual_gain (h : BandGain Γ D η C β)
    {k S U : Finset PlaneSite} (hkS : Disjoint k S) (hU : Disjoint (k ∪ S) U)
    {a δ : ℝ} {ω : Circle × ℂ} (ha : 0 < a) (hδ : 0 ≤ δ) (hs : δ + a ≤ η)
    (ht : ∀ i ∈ S, a • Sweep.position ω i ∈ Metric.thickening δ Γ)
    (hfar : ∀ j ∈ U, ∀ z ∈ Γ, D ≤ dist (a • Sweep.position ω j) z) :
    ∀ᶠ n in atTop, ∀ (hk : k ⊆ planeBox n) (p : Pattern k),
      Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * (δ + a) ^ β := by
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop S),
    tendsto_planeBox.eventually (eventually_ge_atTop U)] with n hSn hUn
  intro hk p
  exact h hk p (Finset.subset_sdiff.mpr ⟨hSn,hkS.symm⟩) (Finset.subset_sdiff.mpr
    ⟨hUn, (hU.mono_left Finset.subset_union_left).symm⟩) ha hδ hs ht hfar

theorem BandGain.loss (h : BandGain Γ D η C β) (ν : CriticalState) : BandLoss ν Γ D η C β := by
  intro k S A B hd hA hB a δ ω ha hδ hs ht hf
  exact planeProfile_abs_info_drop_le_of_gain ν hd hA hB
    (h.eventual_gain hd (Finset.disjoint_union_right.mpr ⟨hA,hB⟩) ha hδ hs ht hf)

theorem exists_band_loss (ν : CriticalState) :
    ∃ β : ℝ, 0 < β ∧ ∀ {Γ : Set ℂ}, CurveCover Γ → ∀ {D : ℝ}, 0 < D →
      ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ BandLoss ν Γ D η C β := by
  obtain ⟨q⟩ := exists_power ν
  refine ⟨(2 * q.α - 1) / 8, q.quarter_pos, ?_⟩
  intro Γ hΓ D hD
  obtain ⟨η,C,hη,hC,h⟩ := exists_band_gain ν q hΓ hD
  exact ⟨η,C,hη,hC,h.loss ν⟩

/-- Mesh and band width may tend to zero together. The sites and
orientation may depend on the index. -/
theorem tendsto_info_drop {I : Type*} {l : Filter I} (ν : CriticalState)
    (hΓ : CurveCover Γ) (hD : 0 < D)
    {k S A B : I → Finset PlaneSite} {a δ : I → ℝ} {ω : I → Circle × ℂ}
    (hs : Tendsto (fun i => δ i + a i) l (𝓝 0))
    (h : ∀ᶠ i in l, Disjoint (k i) (S i) ∧ Disjoint (k i ∪ S i) (A i) ∧
      Disjoint (k i ∪ S i) (B i) ∧ 0 < a i ∧ 0 ≤ δ i ∧
      (∀ x ∈ S i, a i • Sweep.position (ω i) x ∈ Metric.thickening (δ i) Γ) ∧
      (∀ y ∈ A i ∪ B i, ∀ z ∈ Γ, D ≤ dist (a i • Sweep.position (ω i) y) z)) :
    Tendsto (fun i => Partition.info (Pinned.regionProfile (planeLaw ν))
      (k i ∪ S i) (A i) (B i) -
      Partition.info (Pinned.regionProfile (planeLaw ν)) (k i) (A i) (B i)) l (𝓝 0) := by
  obtain ⟨β, hβ, hb⟩ := exists_band_loss ν
  obtain ⟨η,C,hη,_,hl⟩ := hb hΓ hD
  have ht := (hs.rpow_const (p := β) (Or.inr hβ.le)).const_mul C
  rw [Real.zero_rpow hβ.ne', mul_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h, hs.eventually_le_const hη] with i hi he
  obtain ⟨hd,hA,hB,ha,hδ,hS,hf⟩ := hi
  exact hl hd hA hB ha hδ he hS hf

end UniqueCFT.Record
end
