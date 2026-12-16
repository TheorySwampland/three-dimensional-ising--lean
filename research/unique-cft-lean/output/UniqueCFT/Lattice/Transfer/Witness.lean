module

public import UniqueCFT.Lattice.Transfer.Moving
import Mathlib.Tactic.Linarith

/-!
# Bounded local witnesses for pairings with a distant test

One scalar test at a time is enough. Each witness is a bounded continuous
function of the limiting signals and may depend on the lattice index.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy.Transfer QFTModel.Ising3D
open scoped Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {B : ℕ → ι → Type*}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState}

theorem moving_witness
    {σ : ℕ → Ω → SpinConfiguration}
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (R : ∀ n, Rule (B n) E) (F : ∀ n, Label (B n) → ℝ) (hf : ∀ n x, |F n x| ≤ 1)
    (l : List ι) (hall : ∀ i, i ∈ l) (a : ∀ n, SpinConfiguration → Label (B n))
    {s : ℕ → SpinConfiguration → Label E} {y : Ω → Label E}
    (ms : ∀ n, Measurable (s n)) (my : Measurable y)
    (hs : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => s n (σ n ω) i) atTop (𝓝 (y ω i)))
    {G : ℕ → SpinConfiguration → ℝ} (mg : ∀ n, Measurable (G n)) (hg : ∀ n ω, |G n ω| ≤ 1)
    {target : ℕ → ℝ} {δ : ℝ}
    (ht : ∀ᶠ n in atTop, |target n - ∫ τ, G n τ *
      Averaging.replace (R n) (F n) l (s n τ) (a n τ) ∂ν.val.toMeasure| ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Label E → ℝ, Continuous W ∧ (∀ z, |W z| ≤ 1) ∧
      |target n - ∫ ω, G n (σ n ω) * W (y ω) ∂μ| ≤ δ + ε := by
  let a₀ : ∀ n, Label (B n) := fun n => a n (fun _ => false)
  let W n z := Averaging.replace (R n) (F n) l z (a₀ n)
  have hw (n : ℕ) : Continuous (W n) := continuous_replacement (R n) (hf n) l _
  have hb (n : ℕ) (z : Label E) : |W n z| ≤ 1 := Averaging.replace_bound (R n) (hf n) l _ _
  have hu := moving_replacement R F hf l a₀ (x := fun n => s n ∘ σ n)
    (fun n => (ms n).comp (hσ n).measurable) my hs (G := fun n => G n ∘ σ n)
    (fun n => (mg n).comp (hσ n).measurable) (fun n _ => hg n _)
  filter_upwards [ht, hu.abs.eventually_le_const
    (by simpa only [abs_zero] using he : |(0 : ℝ)| < ε)] with n hn hn'
  refine ⟨W n, hw n, hb n, ?_⟩
  have heq (τ : SpinConfiguration) :
      Averaging.replace (R n) (F n) l (s n τ) (a n τ) = W n (s n τ) :=
    Averaging.replace_congr _ _ (fun _ _ => rfl) (fun i hi => (hi (hall i)).elim)
  simp_rw [heq] at hn
  have hmap : (∫ τ, G n τ * W n (s n τ) ∂ν.val.toMeasure) =
      ∫ ω, G n (σ n ω) * W n (s n (σ n ω)) ∂μ := by
    rw [← (hσ n).map_eq]
    exact integral_map (hσ n).measurable.aemeasurable
      ((mg n).mul ((hw n).measurable.comp (ms n))).aestronglyMeasurable
  rw [hmap] at hn
  have hi (z : Ω → Label E) (hz : Measurable z) :
      Integrable (fun ω => G n (σ n ω) * W n (z ω)) μ := by
    exact Integrable.of_bound (((mg n).comp (hσ n).measurable).mul
      ((hw n).measurable.comp hz)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        change ‖G n (σ n ω) * W n (z ω)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg n _)).trans (hb n _))
  refine (abs_sub_le _ (∫ ω, G n (σ n ω) * W n (s n (σ n ω)) ∂μ) _).trans
    (add_le_add hn ?_)
  have hv : Integrable (fun ω => G n (σ n ω) * W n (s n (σ n ω))) μ :=
    hi _ ((ms n).comp (hσ n).measurable)
  rw [← integral_sub hv (hi y my)]
  simp_rw [← mul_sub]
  exact hn'

end UniqueCFT.Transfer
end
