module

public import UniqueCFT.Lattice.Transfer.Grid

/-!
# Replacing a retained planar record by a continuous bulk observable
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Transfer Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {l η D : ℝ} {U : Set ℂ} {a : ℕ → ℝ}
    {S T : ℕ → Finset Site} {H : ℕ → PlaneSite → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℕ → Ω → SpinConfiguration}

/-- The complete spin pattern used by one finite posterior table. -/
def window (U : Set ℂ) (l η a : ℝ) (i : PlaneSite) (S J : Finset Site) :=
  piece U l η a i S ∪ J ∪ wall a l η i

theorem GridCost.witness (c : GridCost ν l η) (ha : IsVanishingMesh a)
    (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η) (hs : η < l / 10) (hlD : l ≤ D)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (hS : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ U, D ≤ dist (latticePoint (a n) y) (lift z))
    (hH : ∀ᶠ n in atTop, ∀ j ∈ cells hU hl, Inside (a n) l η j (H n j))
    {E : ↥(cells hU hl) → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {s : ℕ → SpinConfiguration → Label E} {y : Ω → Label E}
    (ls : ∀ n i, Reads (H n i.val) (fun τ => s n τ i)) (my : Measurable y)
    (hy : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => s n (σ n ω) i) atTop (𝓝 (y ω i)))
    {δ : ℝ} (hr : ∀ᶠ n in atTop, ∀ i : ↥(cells hU hl),
      ReportGap ν (window U l η (a n) i.val (S n) (H n i.val))
        (piece U l η (a n) i.val (S n)) (wall (a n) l η i.val) (fun τ => s n τ i) δ)
    {F G : ℕ → SpinConfiguration → ℝ}
    (lf : ∀ n, SpinLocal (retained hU hl η (a n) (S n)) (F n))
    (hf : ∀ n τ, |F n τ| ≤ 1)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Label E → ℝ, Continuous W ∧ (∀ z, |W z| ≤ 1) ∧
      |(∫ τ, G n τ * F n τ ∂ν.val.toMeasure) - ∫ ω, G n (σ n ω) * W (y ω) ∂μ| ≤
        ((cells hU hl).card : ℝ) * (c.C * δ) + ε := by
  let I := ↥(cells hU hl)
  let A (n : ℕ) (i : I) := piece U l η (a n) i.val (S n)
  let J (n : ℕ) (i : I) := A n i ∪ H n i.val
  let Q (n : ℕ) (i : I) := wall (a n) l η i.val
  let O (n : ℕ) (i : I) := exterior hU hl η (a n) i.val (S n) (T n) (H n)
  let B (n : ℕ) (i : I) := Pattern (A n i)
  let R : ∀ n, Rule (B n) E := fun n i =>
    spinAverage ν (J n i ∪ Q n i) (fun τ => s n τ i) (readPattern (A n i))
  let b : ∀ n, SpinConfiguration → Label (B n) :=
    fun n τ i => readPattern (A n i) τ
  have hq : ∀ᶠ n in atTop, ∀ i, Screen ν (J n i) (Q n i) (O n i)
      (R n i) (fun τ => b n τ i) (fun τ => s n τ i) c.C δ := by
    filter_upwards [c.cut ha hU hl hη hs hlD hS hT hH, hr] with n hn h
    intro i
    obtain ⟨hcut, hodds⟩ := hn i.val i.property
    exact (h i).screen Finset.subset_union_left Finset.subset_union_left
      Finset.subset_union_right ((ls n i).mono Finset.subset_union_right)
      hcut (zero_lt_one.trans_le c.hC) hodds
  have ho : ∀ᶠ n in atTop, ∀ i j, j ≠ i → J n j ⊆ O n i :=
    Eventually.of_forall fun n => exterior_contains hU hl η (a n) (S n) (T n) (H n)
  have ht : ∀ᶠ n in atTop, ∀ i, T n ⊆ O n i :=
    Eventually.of_forall fun _ _ => Finset.subset_union_left
  have ms (n : ℕ) : Measurable (s n) := Measurable.of_eval fun i => (ls n i).measurable
  choose f hbound hrep using
    fun n => retained_factor hU hl η (a n) (S n) (lf n) (hf n)
  filter_upwards [family_witness hσ R f hbound b ms my hy lg hg hq ho ht he] with n hn
  obtain ⟨W, hW, hb, h⟩ := hn
  refine ⟨W, hW, hb, ?_⟩
  have heq (τ) : f n (b n τ) = F n τ := hrep n τ
  rw [show F n = fun τ => f n (b n τ) from (funext heq).symm]
  simpa only [I, Fintype.card_coe] using h

end UniqueCFT.Narrow.Germ
end
