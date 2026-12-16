module

public import UniqueCFT.Lattice.Transfer.TileWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Local bulk approximants for every bounded function of the retained spins

One physical resolution is chosen for each of the finitely many squares.
The approximation cost is independent of the size of the spin alphabets.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Sharp Bornology Entropy Entropy.Transfer Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {l η D : ℝ} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {U : Set ℂ} {S T : ℕ → Finset Site}
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration} {V : Set Position}

theorem TileWindows.retained_witness (hw : TileWindows ν p a σ P m V)
    (hm : m ≤ mΩ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η) (hs : η < l / 10) (hlD : l ≤ D)
    (hv : ∀ i ∈ cells hU hl, shell l η i ⊆ V)
    (hS : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ U, D ≤ dist (latticePoint (a n) y) (lift z))
    {F G : ℕ → SpinConfiguration → ℝ}
    (lf : ∀ n, SpinLocal (retained hU hl η (a n) (S n)) (F n))
    (hf : ∀ n τ, |F n τ| ≤ 1)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Ω → ℝ, Measurable[m] W ∧ (∀ ω, |W ω| ≤ 1) ∧
      |(∫ τ, G n τ * F n τ ∂ν.val.toMeasure) - ∫ ω, G n (σ n ω) * W ω ∂P| ≤ ε := by
  obtain ⟨c⟩ := grid_cost ν hl hη
  let N := ((cells hU hl).card : ℝ)
  let δ := ε / 2 / (N * c.C + 1)
  have hC := zero_lt_one.trans_le c.hC
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have herr : N * (c.C * δ) + ε / 2 ≤ ε := by
    have heq : (N * c.C + 1) * δ = ε / 2 :=
      mul_div_cancel₀ _ (by positivity : N * c.C + 1 ≠ 0)
    linarith
  choose M h hh hM hd hq hr using exists_band_gap ν hμ.1 hη hs hδ
  let I := ↥(cells hU hl)
  let B i := bandLabels l η i (hh i)
  let H n i := sensed (B i) (a n) (h i)
  let E (i : I) := EuclideanSpace ℝ ↥(B i.val)
  let s : ℕ → SpinConfiguration → Label E := fun n τ i =>
    tileSignal ν (B i.val) (hμ.1.1 n) (hh i.val) ((radius (a n) l η : ℝ) / M i.val) τ
  choose Y hY ht using fun i : I => hw.signal hμ hK hη hs i.val (hv _ i.property)
    (hh i.val) (hd i.val) (hq i.val) (hM i.val)
  let y : Ω → Label E := fun ω i => Y i ω
  have my : Measurable[m] y := by
    let _ := m
    exact Measurable.of_eval hY
  have hy : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => s n (σ n ω) i) atTop (𝓝 (y ω i)) :=
    ae_all_iff.mpr ht
  have ls (n : ℕ) (i : I) : Reads (H n i.val) (fun τ => s n τ i) :=
    reads_tileSignal ν (B i.val) (hμ.1.1 n) (hh i.val) _
  have hi : ∀ᶠ n in atTop, ∀ i ∈ cells hU hl, Inside (a n) l η i (H n i) := by
    filter_upwards [hμ.1.2.eventually_le_const (show 0 < η / 8192 by positivity)] with n hn
    exact fun i _ _ hx => band_sensed (hμ.1.1 n) hη hs hn (hh i) (hd i) hx
  have hgap : ∀ᶠ n in atTop, ∀ i : I,
      ReportGap ν (window U l η (a n) i.val (S n) (H n i.val))
        (piece U l η (a n) i.val (S n)) (wall (a n) l η i.val) (fun τ => s n τ i) δ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [hS, hr i.val, hμ.1.2.eventually_le_const (show 0 < η / 64 by positivity)]
      with n hn hgap hsmall
    exact hgap _ _ (fun _ hx => inner_sites (hμ.1.1 n) hη hs hsmall (piece_inner hn hx))
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
      (Finset.subset_union_right.trans Finset.subset_union_left)
  filter_upwards [c.witness hμ.1 hU hl hη hs hlD hσ hS hT hi ls (my.mono hm le_rfl) hy
    hgap lf hf lg hg (half_pos he)] with n hn
  obtain ⟨W, hW, hb, h⟩ := hn
  refine ⟨W ∘ y, ?_, fun ω => hb (y ω), h.trans herr⟩
  let _ := m
  exact hW.measurable.comp my

end UniqueCFT.Narrow.Germ
end
