module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling.Definition
public import StressTensor.IsingIII.Conservation.Scale.Geometry
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Relative translation at vanishing physical range -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

open Filter MeasureTheory
open scoped Topology

theorem PhysicalFlat.flat {a δ : ℝ} {r : ℕ} {S : Finset Site} {v : Site → ℝ}
    (h : PhysicalFlat δ a S v) (ha : 0 < a) (hr : a * r ≤ δ) : Flat r S v :=
  fun p hp z hz => h p hp (p+z) ((lattice_dist_le ha p hz).trans hr)

/-- At every sufficiently small positive spacing the response still has
a finite contact box. The stencil, probe and velocity can all depend on
the spacing. -/
theorem eventually_relative_contact {β : ℝ} (hβ : 0 < β)
    {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading} {S V : ℝ → Finset Site}
    {G : ℝ → Reading} {v : ℝ → Site → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
      Contact β (m a) (divergence (J a)) ∧ Reads (S a) (G a) ∧
      (∀ p, p ∉ V a → v a p = 0) ∧ PhysicalFlat δ a (S a) (v a)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ L, Contact β L (response (J a) (G a) (V a) (v a)) := by
  filter_upwards [h, eventually_margin hδ hm] with a ha he
  obtain ⟨hJ, hc, hG, hv, hf⟩ := ha
  exact relative_translation_contact hβ hJ hc hG hv (hf.flat he.1 he.2)

/-- An exact contact divergence with vanishing physical range has zero
relative translation response on every sufficiently fine grid. No bound
on the multiplicative renormalisation is required. -/
theorem eventually_relative_translation (ν : CriticalState)
    {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading} {S V : ℝ → Finset Site}
    {G : ℝ → Reading} {v : ℝ → Site → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
      Contact criticalBeta (m a) (divergence (J a)) ∧ Reads (S a) (G a) ∧
      (∀ p, p ∉ V a → v a p = 0) ∧ PhysicalFlat δ a (S a) (v a)) (c : ℝ → ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c a * (∫ σ, response (J a) (G a) (V a) (v a) σ ∂ν.val.toMeasure) = 0 := by
  filter_upwards [h, eventually_margin hδ hm] with a ha he
  obtain ⟨hJ, hc, hG, hv, hf⟩ := ha
  rw [critical_relative_translation ν hJ hc hG hv (hf.flat he.1 he.2), mul_zero]

/-- In particular a nonzero proposed Ward response cannot be a limit
of such expectations. -/
theorem relative_translation_limit (ν : CriticalState)
    {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading} {S V : ℝ → Finset Site}
    {G : ℝ → Reading} {v : ℝ → Site → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : (fun a => (m a : ℝ)) =o[𝓝[>] (0 : ℝ)] (fun a => 1 / a))
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
      Contact criticalBeta (m a) (divergence (J a)) ∧ Reads (S a) (G a) ∧
      (∀ p, p ∉ V a → v a p = 0) ∧ PhysicalFlat δ a (S a) (v a))
    {c : ℝ → ℝ} {b : ℝ} :
    Tendsto (fun a => c a * (∫ σ, response (J a) (G a) (V a) (v a) σ ∂ν.val.toMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 b) ↔ b = 0 := by
  have he := eventually_relative_translation ν hδ ((sublinear_radius_iff m).mp hm) h c
  have hz : Tendsto (fun a => c a * (∫ σ, response (J a) (G a) (V a) (v a) σ ∂ν.val.toMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
  exact ⟨fun ht => tendsto_nhds_unique ht hz, fun e => e.symm ▸ hz⟩

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling
