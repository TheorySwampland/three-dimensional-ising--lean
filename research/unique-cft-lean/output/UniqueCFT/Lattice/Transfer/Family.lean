module

public import UniqueCFT.Lattice.Transfer.Witness
import Mathlib.Tactic.Linarith

/-! From the finite table of separated reports to a bounded continuous
test of the limiting signals. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open scoped Topology

theorem Reads.measurable {V : Type*} [MeasurableSpace V] {A : Finset Site}
    {f : SpinConfiguration → V} (h : Reads A f) : Measurable f := by
  have hm : Measurable (readPattern A) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [← show (record f (R := A)) ∘ readPattern A = f from funext fun σ => h.record_eq σ]
  exact (measurable_of_countable _).comp hm

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {B : ℕ → ι → Type*}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState}

theorem family_witness
    {σ : ℕ → Ω → SpinConfiguration}
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {I H O : ℕ → ι → Finset Site} {T : ℕ → Finset Site}
    (R : ∀ n, Rule (B n) E) (F : ∀ n, Label (B n) → ℝ) (hf : ∀ n x, |F n x| ≤ 1)
    (a : ∀ n, SpinConfiguration → Label (B n)) {s : ℕ → SpinConfiguration → Label E}
    (ms : ∀ n, Measurable (s n)) {y : Ω → Label E} (my : Measurable y)
    (hs : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => s n (σ n ω) i) atTop (𝓝 (y ω i)))
    {G : ℕ → SpinConfiguration → ℝ} (lg : ∀ n, SpinLocal (T n) (G n))
    (hg : ∀ n ω, |G n ω| ≤ 1) {C δ : ℝ}
    (hr : ∀ᶠ n in atTop, ∀ i, Screen ν (I n i) (H n i) (O n i)
      (R n i) (fun τ => a n τ i) (fun τ => s n τ i) C δ)
    (ho : ∀ᶠ n in atTop, ∀ i j, j ≠ i → I n j ⊆ O n i)
    (ht : ∀ᶠ n in atTop, ∀ i, T n ⊆ O n i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Label E → ℝ, Continuous W ∧ (∀ z, |W z| ≤ 1) ∧
      |(∫ τ, G n τ * F n (a n τ) ∂ν.val.toMeasure) - ∫ ω, G n (σ n ω) * W (y ω) ∂μ| ≤
        (Fintype.card ι : ℝ) * (C * δ) + ε := by
  have hm (n : ℕ) : Measurable (G n) := Reads.measurable (A := T n) (lg n)
  refine moving_witness hσ R F hf Finset.univ.toList (by simp) a ms my hs hm hg ?_ he
  filter_upwards [hr, ho, ht] with n hn h₁ h₂
  have hall := replace_all (a := a n) (s := s n) hn h₁ (hf n)
    (fun i => (lg n).mono (h₂ i)) (hg n) Finset.univ.toList (Finset.nodup_toList _)
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, Finset.length_toList,
    Finset.card_univ] using hall

end UniqueCFT.Transfer
end
