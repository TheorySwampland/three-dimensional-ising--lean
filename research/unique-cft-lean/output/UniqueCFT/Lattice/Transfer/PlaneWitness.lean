module

public import UniqueCFT.Lattice.Transfer.Retained
public import UniqueCFT.Lattice.Transfer.Retreat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Plane records tested from positive bulk distance

The single-copy coupling is arbitrary. Only a countable list of fixed
physical magnetic windows in the prescribed neighborhood is needed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Sharp Bornology Entropy Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {d D : ℝ} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {U : Set ℂ} {S T : ℕ → Finset Site}
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration} {F G : ℕ → SpinConfiguration → ℝ}

theorem TileWindows.plane_witness
    (hw : TileWindows ν p a σ P m (Metric.thickening d (lift '' U)))
    (hm : m ≤ mΩ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hU : IsBounded U) (hd : 0 < d) (hD : 0 < D)
    (hS : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0)
    (hU' : ∀ᶠ n in atTop, ∀ x ∈ S n, planePoint (a n) x ∈ U)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ U, D ≤ dist (latticePoint (a n) y) (lift z))
    (lf : ∀ n, SpinLocal (S n) (F n)) (hf : ∀ n τ, |F n τ| ≤ 1)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Ω → ℝ, Measurable[m] W ∧ (∀ ω, |W ω| ≤ 1) ∧
      |(∫ ω, G n (σ n ω) * F n (σ n ω) ∂P) - ∫ ω, G n (σ n ω) * W ω ∂P| ≤ ε := by
  let l := min D (d / 40)
  have hl : 0 < l := by unfold l; positivity
  have hlD : l ≤ D := min_le_left _ _
  have hld : l < d / 20 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨η, hη, hs, ht⟩ := exists_uniform_retreat ν hμ.1 hU hl hD (half_pos he)
  let R n := recordPrediction ν.val (S n) (retained hU hl η (a n) (S n)) (F n)
  have lr (n : ℕ) : SpinLocal (retained hU hl η (a n) (S n)) (R n) :=
    recordPrediction_local ν.val _ _ _
  have hr (n : ℕ) (τ) : |R n τ| ≤ 1 := recordMean_abs_le ν.val _ _ _ (hf n) _
  have hv := fun i hi => shell_neighborhood (i := i) hU hl hη hld hi
  filter_upwards [hS, hU', hT, ht, hw.retained_witness hm hμ hK hσ hU hl hη hs hlD hv hS hT
    lr hr lg hg (half_pos he)] with n hp hu hfar h₁ h₂
  obtain ⟨W, hW, hb, hw⟩ := h₂
  refine ⟨W, hW, hb, ?_⟩
  have heq : (∫ τ, G n τ * F n τ ∂ν.val.toMeasure) = ∫ ω, G n (σ n ω) * F n (σ n ω) ∂P := by
    rw [← (hσ n).map_eq]
    exact integral_map (hσ n).measurable.aemeasurable
      ((Reads.measurable (lg n)).mul (Reads.measurable (lf n))).aestronglyMeasurable
  rw [← heq]
  refine (abs_sub_le _ (∫ τ, G n τ * R n τ ∂ν.val.toMeasure) _).trans ?_
  exact (add_le_add (h₁ hp hu hfar (lf n) (hf n) (lg n) (hg n)) hw).trans_eq (add_halves ε)

end UniqueCFT.Narrow.Germ
end
