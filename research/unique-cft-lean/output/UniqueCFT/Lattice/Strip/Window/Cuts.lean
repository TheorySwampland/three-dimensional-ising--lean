module

public import UniqueCFT.Lattice.Strip.Window.Omitted
public import UniqueCFT.Lattice.Strip.Window.BandVariation
public import UniqueCFT.Lattice.Strip.Window.PatchFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cut along a fixed rectifiable separator gives arbitrarily small
omitted variation. The width is chosen first, independently of the
lattice mesh, and the mesh is then taken small for that one cut. -/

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

/-- Geometry and four unconditioned kernel limits for each fixed strip.
The retained sets may depend on the strip width and the sample scale. -/
def Cuts (ν : CriticalState) (μ : Measure Ω) (σ : ℕ → Ω → (PlaneSite → Bool))
    (a : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (S E F : ℕ → Finset PlaneSite) : Prop :=
  ∃ (D : ℝ) (γ : ℝ → ℂ) (u v : ℝ), 0 < D ∧ BoundedVariationOn γ (Set.Icc u v) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ D → ∃ L R B : ℕ → Finset PlaneSite,
      Four (planeLaw ν) μ σ S L R F ∧ ∀ᶠ n in atTop,
        E n = (L n ∪ R n) ∪ B n ∧
        (∀ i ∈ B n, InTube γ u v δ (a n • Sweep.position (ω n) i)) ∧
        ∀ i ∈ B n, ∀ j ∈ S n, D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)

/-- One fixed strip width works uniformly over all conditioning sets
and all choices of the retained pieces. -/
theorem strip_control (ν : CriticalState) {D u v : ℝ} {γ : ℝ → ℂ}
    (hD : 0 < D) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ D ∧ ∀ᶠ n in atTop,
      ∀ (ξ : Circle × ℂ) (B S : Finset PlaneSite),
        (∀ i ∈ B, InTube γ u v δ (a n • Sweep.position ξ i)) →
        (∀ i ∈ B, ∀ j ∈ S, D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
        Disjoint S B ∧ ∀ (K : Finset PlaneSite) (z : Pattern K),
          variation (PinnedLaw (planeLaw ν) z) B S ≤ ε := by
  obtain ⟨q⟩ := exists_power ν
  let Lγ := (eVariationOn γ (Set.Icc u v)).toReal
  have hm : Tendsto (fun δ : ℝ => δ + δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hi : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ D :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const hD)
  obtain ⟨δ, ⟨hδ, hd⟩, he, hs⟩ := (hi.and
    ((q.eventually_small hm hD).and ((q.tendsto_cost hm Lγ D).eventually_le_const hε))).exists
  refine ⟨δ, hδ, hd, ?_⟩
  filter_upwards [hp, ha.eventually_le_const hδ] with n hn' hmesh
  intro ξ B S hband hsep
  have hdis : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro i hi hbi
    have h₀ := (hsep i hbi i hi).trans (radius_le_distance hn' ξ i i)
    rw [dist_self] at h₀
    exact hD.not_ge h₀
  have hd' := add_le_add_right hmesh δ
  have hsmall := (mul_le_mul_of_nonneg_left hd'
    (by positivity : (0 : ℝ) ≤ 3 * q.b)).trans he
  refine ⟨hdis, fun K z => (band_variation z ν q hn' hδ.le hD hsmall hγ hband hsep).trans ?_⟩
  have hc := q.cost_pos (L := Lγ) ENNReal.toReal_nonneg hD
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_pos hδ hn').le hd' q.residual_pos.le)
    hc.le).trans hs

theorem Cuts.omitted (h : Cuts ν μ σ a ω S E F)
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n) :
    Omitted (planeLaw ν) μ σ S E F := by
  obtain ⟨D, γ, u, v, hD, hγ, hcuts⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hd, he⟩ := strip_control ν hD hγ ha hp hε
  obtain ⟨L, R, B, hfour, ht⟩ := hcuts δ hδ hd
  refine ⟨L, R, B, hfour, ?_⟩
  filter_upwards [ht, he] with n hn hv
  exact ⟨hn.1, hv (ω n) (B n) (S n) hn.2.1 hn.2.2⟩

variable [IsFiniteMeasure μ]

theorem Cuts.positive (h : Cuts ν μ σ a ω S E F)
    (hσ : ∀ n, MeasurePreserving (σ n) μ (planeLaw ν).toMeasure)
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n)
    {C : ℝ} (hc : 0 < C) (hb : Bounded (planeLaw ν) S F C) :
    PositiveLimit μ (fun n z => ratio (planeLaw ν) (S n) (E n) (F n) (σ n z)) :=
  (h.omitted ha hp).positive (positive_planeLaw ν) hσ hc hb

end Likelihood

end UniqueCFT.StripWindow
end
