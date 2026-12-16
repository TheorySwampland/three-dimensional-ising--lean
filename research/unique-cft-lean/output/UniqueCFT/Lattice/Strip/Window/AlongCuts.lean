module

public import UniqueCFT.Lattice.Strip.Window.Along
public import UniqueCFT.Lattice.Strip.Window.Cuts
import Mathlib.Tactic.Positivity

/-! Each separated kernel may require its own subsequence. A countable
family of cuts approaching the original window suffices to extract a
single scale sequence for the uncut likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Narrow QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

namespace Likelihood

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {σ : ℕ → Ω → (PlaneSite → Bool)}
    {a : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {S E F : ℕ → Finset PlaneSite}

def AlongCuts (ν : CriticalState) (μ : Measure Ω) (σ : ℕ → Ω → (PlaneSite → Bool))
    (a : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (S E F : ℕ → Finset PlaneSite) : Prop :=
  ∃ (D : ℝ) (γ : ℝ → ℂ) (u v : ℝ), 0 < D ∧ BoundedVariationOn γ (Set.Icc u v) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ D → ∃ L R B : ℕ → Finset PlaneSite,
      Extracts (fun k => Four (planeLaw ν) μ (σ ∘ k) (S ∘ k) (L ∘ k) (R ∘ k) (F ∘ k)) ∧
      ∀ᶠ n in atTop, E n = (L n ∪ R n) ∪ B n ∧
        (∀ i ∈ B n, InTube γ u v δ (a n • Sweep.position (ω n) i)) ∧
        ∀ i ∈ B n, ∀ j ∈ S n, D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)

theorem AlongCuts.extract (h : AlongCuts ν μ σ a ω S E F) :
    Extracts (fun k => Cuts ν μ (σ ∘ k) (a ∘ k) (ω ∘ k) (S ∘ k) (E ∘ k) (F ∘ k)) := by
  obtain ⟨D, γ, u, v, hD, hγ, hcuts⟩ := h
  let w (j : ℕ) := min D (1 / ((j : ℝ) + 1))
  have hw j : 0 < w j := lt_min hD (by positivity)
  choose L R B hf hg using fun j => hcuts (w j) (hw j) (min_le_left _ _)
  have hall := Extracts.all hf (fun j => retained_four (planeLaw ν) μ σ S (L j) (R j) F)
  intro k hk
  obtain ⟨l, hl, hu⟩ := hall k hk
  refine ⟨l, hl, D, γ, u, v, hD, hγ, fun δ hδ _ => ?_⟩
  obtain ⟨j, hj⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
    hδ).exists
  have hwδ : w j ≤ δ := (min_le_right _ _).trans hj
  refine ⟨L j ∘ k ∘ l, R j ∘ k ∘ l, B j ∘ k ∘ l, hu j, ?_⟩
  filter_upwards [(hk.comp hl).tendsto_atTop.eventually (hg j)] with n hn
  refine ⟨hn.1, fun i hi => ?_, hn.2.2⟩
  obtain ⟨t, ht, hd⟩ := hn.2.1 i hi
  exact ⟨t, ht, hd.trans hwδ⟩

/-- A positive limit of the full conditional likelihood is available
after every prescribed initial extraction. -/
def AlongRatio (ν : CriticalState) (μ : Measure Ω) (σ : ℕ → Ω → (PlaneSite → Bool))
    (S E F : ℕ → Finset PlaneSite) : Prop :=
  Extracts (fun k => PositiveLimit μ
    ((fun n z => ratio (planeLaw ν) (S n) (E n) (F n) (σ n z)) ∘ k))

variable [IsFiniteMeasure μ]

theorem AlongCuts.ratio_limit (h : AlongCuts ν μ σ a ω S E F)
    (hσ : ∀ n, MeasurePreserving (σ n) μ (planeLaw ν).toMeasure)
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n)
    {C : ℝ} (hc : 0 < C) (hb : Bounded (planeLaw ν) S F C) :
    AlongRatio ν μ σ S E F := by
  intro k hk
  obtain ⟨l, hl, ht⟩ := h.extract k hk
  have hu := (hk.comp hl).tendsto_atTop
  exact ⟨l, hl, ht.positive (fun n => hσ _) (ha.comp hu) (hu.eventually hp) hc
    (hu.eventually hb)⟩

end Likelihood

end UniqueCFT.StripWindow
end
