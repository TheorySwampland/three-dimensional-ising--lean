module

public import UniqueCFT.Lattice.Strip.Window.Four
public import UniqueCFT.Lattice.Strip.Window.BoundedLimit
public import UniqueCFT.Lattice.Strip.Window.BandError
public import UniqueCFT.Lattice.Strip.Window.OddsLimit
import Mathlib.Tactic.Positivity

/-! Taking fixed cuts first and then removing the omitted bands.
The thin-strip estimates hold uniformly over the prior on the entire
remaining record. The limiting likelihood inherits both bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure (ι → Bool)} {μ : Measure Ω}
    {σ : ℕ → Ω → (ι → Bool)} {S E F : ℕ → Finset ι} {C : ℝ}

theorem mem_ratio (ν : ProbabilityMeasure (ι → Bool)) (S E F : Finset ι) :
    MemLp (ratio ν S E F) 2 ν.toMeasure :=
  (memLp_two_iff_integrable_sq (measurable_ratio ν S E F).aestronglyMeasurable).mpr
    (integrable_ratio ν E S F (· ^ 2))

/-- Sufficient separated comparisons with arbitrarily small omitted
variation. Each comparison uses one fixed macroscopic resolution. -/
def Omitted (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (S E F : ℕ → Finset ι) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ L R B : ℕ → Finset ι,
    Four ν μ σ S L R F ∧ ∀ᶠ n in atTop,
      E n = (L n ∪ R n) ∪ B n ∧ Disjoint (S n) (B n) ∧
      ∀ (K : Finset ι) (z : Pattern K), variation (PinnedLaw ν z) (B n) (S n) ≤ δ

/-- A common bound before and after omitting any part of the record. -/
def Bounded (ν : ProbabilityMeasure (ι → Bool)) (S F : ℕ → Finset ι) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ E x, 1 ≤ C * ratio ν (S n) E (F n) x ∧ ratio ν (S n) E (F n) x ≤ C

variable [IsFiniteMeasure μ]

theorem Omitted.strong (h : Omitted ν μ σ S E F) (hp : Positive ν)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.toMeasure) (hc : 0 < C)
    (hb : Bounded ν S F C) :
    ∃ v : Lp ℝ 2 μ,
      Tendsto (fun n => ((mem_ratio ν (S n) (E n) (F n)).comp_measurePreserving
        (hσ n)).toLp _) atTop (𝓝 v) ∧
      TendstoInMeasure μ (fun n ω => ratio ν (S n) (E n) (F n) (σ n ω)) atTop v ∧
      ∀ᵐ ω ∂μ, 1 ≤ C * v ω ∧ v ω ≤ C := by
  let r (A : ℕ → Finset ι) (n : ℕ) := ratio ν (S n) (A n) (F n) ∘ σ n
  have hm (A : ℕ → Finset ι) (n) : MemLp (r A n) 2 μ :=
    (mem_ratio ν _ _ _).comp_measurePreserving (hσ n)
  have hu (A) : ∀ᶠ n in atTop, ∀ ω, |r A n ω| ≤ C := by
    filter_upwards [hb] with n hn
    intro ω
    rw [show r A n ω = ratio ν (S n) (A n) (F n) (σ n ω) from rfl,
      abs_of_pos (ratio_pos hp _ _ _ _)]
    exact (hn _ _).2
  suffices hs : ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (hm E n).toLp _) atTop (𝓝 v) ∧
      TendstoInMeasure μ (r E) atTop v by
    obtain ⟨v, hv, ht⟩ := hs
    exact ⟨v, hv, ht, limit_bounds ht (hb.mono fun n hn ω => hn (E n) (σ n ω))⟩
  apply bounded_limit (hm E) hc (hu E)
  intro δ hδ
  obtain ⟨L, R, B, hf, he⟩ := h (δ / (2 * C)) (by positivity)
  let A := fun n => L n ∪ R n
  refine ⟨r A, hm A, hf.limit hp (fun n => (hσ n).measurable), hu A, ?_⟩
  filter_upwards [he, hb] with n hn hbn
  obtain ⟨heq, hd, hv⟩ := hn
  let g (x) := |ratio ν (S n) (E n) (F n) x - ratio ν (S n) (A n) (F n) x|
  have hg : Measurable g := ((measurable_ratio ν _ _ _).sub (measurable_ratio ν _ _ _)).abs
  change (∫ ω, g (σ n ω) ∂μ) ≤ δ
  rw [← integral_map (hσ n).measurable.aemeasurable hg.aestronglyMeasurable, (hσ n).map_eq]
  unfold g
  rw [heq]
  exact (remove_band hp hd (fun x => (hbn _ x).2) (fun x => (hbn _ x).2)
    (hv _) (hv _)).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem Omitted.positive (h : Omitted ν μ σ S E F) (hp : Positive ν)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.toMeasure) (hc : 0 < C) (hb : Bounded ν S F C) :
    PositiveLimit μ (fun n ω => ratio ν (S n) (E n) (F n) (σ n ω)) := by
  obtain ⟨v, _, ht, hv⟩ := h.strong hp hσ hc hb
  exact ⟨v, ht, hv.mono fun _ he => pos_of_mul_pos_right (zero_lt_one.trans_le he.1) hc.le⟩

end Likelihood

end UniqueCFT.StripWindow
end
