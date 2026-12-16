module

public import UniqueCFT.Lattice.Curve.CommonGap
public import UniqueCFT.Entropy.Curve.CommonUpper
import Mathlib.Tactic.Linarith

/-! Recovering a common record by cutting a single thin strip. A
bound on the information in the strip uses only a lower comparison
for reading it after the smaller record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Record Set Filter PulseWord.Algebra
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {N : ℕ → ℝ} {P Q A Y Γ : Set ℂ} {d ε : ℝ}

theorem band_error_small (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hc : CurveCover Γ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 d, ∀ ⦃P Q A Y⦄, BandCut Γ d δ P Q A Y →
      ∀ᶠ n in atTop, BandError (Pinned.regionProfile (planeLaw ν)) (N n) P Q A Y ε := by
  obtain ⟨p⟩ := exists_power ν
  obtain ⟨η,C,hη,_,hg⟩ := exists_band_gain ν p hc hd
  let b := (2*p.α-1)/8
  have hb : 0 < b := p.quarter_pos
  have ht : Tendsto (fun x : ℝ => C*x^b) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) tendsto_id
    have hv := (hu.rpow_const (p := b) (Or.inr hb.le)).const_mul C
    rw [Real.zero_rpow hb.ne',mul_zero] at hv
    exact hv
  obtain ⟨δ,hδ,hs⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (min d η) from
    Ioo_mem_nhdsGT (lt_min hd hη)).and (ht.eventually_lt_const hε)).exists
  refine ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩,?_⟩
  intro P Q A Y h
  have hδ' := hδ.2.trans_le (min_le_right _ _)
  have ht' : Tendsto (fun n => δ + (N n)⁻¹) atTop (𝓝 δ) := by
    simpa only [add_zero,Pi.inv_apply] using hN.inv_tendsto_atTop.const_add δ
  have hu := (ht'.rpow_const (p := b) (Or.inr hb.le)).const_mul C
  filter_upwards [hN.eventually (eventually_gt_atTop 0),ht'.eventually_le_const hδ',
    hu.eventually_le_const hs] with n hn he hle
  have ho := h.error ν hg hn hδ.1.le he
  exact ⟨ho.quantum.trans hle,ho.classical.trans hle,ho.deleted.trans hle⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D : Set ℂ → VonNeumannAlgebra H} {Ω : H}

theorem transfer_of_separated (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hΩ : ‖Ω‖ = 1) (hm : Monotone D) (hw : Windows P A Y) (hp : CurveCover (frontier P))
    (ha : CurveCover (frontier A)) (hy : CurveCover (frontier Y))
    (hd : Disjoint (closure A) (closure Y))
    {f : Set ℂ → ℕ → ℝ} {T X : VonNeumannAlgebra H} (ht : Apart (join (D P) T) X)
    (hf : LowerCost (f P) (chargeAt Ω (D P) (join (D P) T) X))
    (he : ∀ ⦃Q n ε⦄, BandError (Pinned.regionProfile (planeLaw ν)) (N n) P Q A Y ε →
      |f P n - f Q n| ≤ ε)
    (hl : ∀ ⦃Q⦄, IsOpen Q → CurveCover (frontier Q) → Q ⊆ P →
      LowerCost (fun n => readReading (Pinned.regionProfile (planeLaw ν)) (N n) Q A P)
        (chargeAt Ω (D Q) (D P) X))
    (hu : ∀ ⦃L R⦄, IsOpen L → IsOpen R → CurveCover (frontier L) → CurveCover (frontier R) →
      L ⊆ P → R ⊆ P → Disjoint (closure (A ∪ L)) (closure (Y ∪ R)) →
      Disjoint (closure A) (closure (P \ closure L)) →
      Disjoint (closure Y) (closure (P \ closure R)) →
      UpperReading (f (L ∪ R)) (chargeAt Ω (D (L ∪ R)) (join (D (L ∪ R)) T) X)) :
    Converges (f P) (chargeAt Ω (D P) (join (D P) T) X) := by
  obtain ⟨Γ,hΓ,d,hD,hcut⟩ := common_sep hw hp ha hy hd
  apply hf.of_cut
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := band_error_small ν hN hΓ hD hε
  obtain ⟨L,R,h,hL,hR,cL,cR,hsep⟩ := hcut δ hδ.1
  obtain ⟨hg,hg'⟩ := h.gaps hδ.2 hsep
  have cq := (cL.union cR).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))
  exact ⟨_,_,_,_,hu hL hR cL cR (subset_union_left.trans h.inside)
    (subset_union_right.trans h.inside) hsep hg hg',hl (hL.union hR) cq h.inside,
    charge_record_le hΩ ht (hm h.inside),(hb h).mono fun _ hn => ⟨he hn,hn.deleted⟩⟩

theorem common_of_separated (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hΩ : ‖Ω‖ = 1) (hm : Monotone D) (hw : Windows P A Y) (hp : CurveCover (frontier P))
    (ha : CurveCover (frontier A)) (hy : CurveCover (frontier Y))
    (hd : Disjoint (closure A) (closure Y))
    (hq : Apart (join (D P) (M Y)) (M A)) (hc : Apart (join (D P) (D Y)) (M A))
    (h₁ : LowerCost (fun n => pinReading (Pinned.regionProfile (planeLaw ν)) (N n) P ∅ A Y)
      (chargeAt Ω (D P) (join (D P) (M Y)) (M A)))
    (h₂ : LowerCost (fun n => readReading (Pinned.regionProfile (planeLaw ν)) (N n) P A Y)
      (chargeAt Ω (D P) (join (D P) (D Y)) (M A)))
    (hl : ∀ ⦃Q⦄, IsOpen Q → CurveCover (frontier Q) → Q ⊆ P →
      LowerCost (fun n => readReading (Pinned.regionProfile (planeLaw ν)) (N n) Q A P)
        (chargeAt Ω (D Q) (D P) (M A)))
    (hu : ∀ ⦃L R⦄, IsOpen L → IsOpen R → CurveCover (frontier L) → CurveCover (frontier R) →
      L ⊆ P → R ⊆ P → Disjoint (closure (A ∪ L)) (closure (Y ∪ R)) →
      Disjoint (closure A) (closure (P \ closure L)) →
      Disjoint (closure Y) (closure (P \ closure R)) →
      CommonUpper (Pinned.regionProfile (planeLaw ν)) N Ω M D (L ∪ R) A Y) :
    CommonTransfer (Pinned.regionProfile (planeLaw ν)) N Ω M D P A Y := by
  constructor
  · refine transfer_of_separated ν hN hΩ hm hw hp ha hy hd
      (f := fun Q n => pinReading (Pinned.regionProfile (planeLaw ν)) (N n) Q ∅ A Y) hq h₁
      (fun _ _ _ he => he.quantum) hl ?_
    exact fun _ _ hL hR cL cR iL iR hs hg hg' => (hu hL hR cL cR iL iR hs hg hg').quantum
  refine transfer_of_separated ν hN hΩ hm hw hp ha hy hd
    (f := fun Q n => readReading (Pinned.regionProfile (planeLaw ν)) (N n) Q A Y) hc h₂
    (fun _ _ _ he => he.classical) hl ?_
  exact fun _ _ hL hR cL cR iL iR hs hg hg' => (hu hL hR cL cR iL iR hs hg hg').classical

end UniqueCFT.Entropy.Sweep.Curve
end
