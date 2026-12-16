module

public import UniqueCFT.Lattice.Strip.Window.OddsTrace
public import UniqueCFT.Lattice.Planar.Transform

/-! Planar records sampled in a fixed orientation with a vanishing
physical offset. All choices at the moving boundary give the same
regularity certificate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Set Filter Metric Bornology QFTModel.Ising3D Coupling
open scoped Topology

variable {a : ℕ → ℝ} {S : ℕ → Finset PlaneSite} {U : Set ℂ}

private theorem near_boundary {d : ℝ} {x y : ℂ} (h : dist x y < d)
    (hy : y ∈ closure U) (hx : x ∉ U) : x ∈ thickening d (frontier U) := by
  by_cases h' : x ∈ closure U
  · exact self_subset_thickening (dist_nonneg.trans_lt h) _
      (show x ∈ frontier U from ⟨h', fun he => hx (interior_subset he)⟩)
  exact thickening_subset_of_subset d frontier_closure_subset
    (Germ.near_frontier isClosed_closure h' (mem_thickening_iff.mpr ⟨y, hy, h⟩))

theorem RegularRecord.of_perturbed (hU : IsBounded U) (hΓ : CurveCover (frontier U))
    (y : ℕ → PlaneSite → ℂ)
    (hy : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i, dist (planarPoint (a n) i) (y n i) < d)
    (hs : ∀ᶠ n in atTop, ∀ i, i ∈ S n → y n i ∈ closure U)
    (hf : ∀ᶠ n in atTop, ∀ i, y n i ∈ interior U → i ∈ S n) :
    RegularRecord a S := by
  refine ⟨U, frontier U, hU, hU.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure, hΓ, Subset.rfl, ?_⟩
  intro d hd
  filter_upwards [hy d hd, hs, hf] with n hn hm hk
  intro i hi
  constructor
  · intro he
    exact of_not_not fun h => hi (near_boundary (hn i) (hm i he) h)
  · intro hx
    apply hk i
    by_contra he
    have hy' : y n i ∈ closure Uᶜ := by rwa [closure_compl]
    have hb := near_boundary (hn i) hy' (show planarPoint (a n) i ∉ Uᶜ from not_not.mpr hx)
    rw [frontier_compl] at hb
    exact hi hb

theorem RegularRecord.of_shifted (hU : IsBounded U) (hΓ : CurveCover (frontier U))
    {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∀ i, i ∈ S n ↔ planarPoint (a n) i + b n ∈ U) :
    RegularRecord a S := by
  apply RegularRecord.of_perturbed hU hΓ (fun n i => planarPoint (a n) i + b n)
  · intro d hd
    filter_upwards [Metric.tendsto_nhds.mp hb _ hd] with n hn
    intro i
    simpa only [dist_self_add_right, dist_zero_right] using hn
  · exact hs.mono fun _ hn i hi => subset_closure ((hn i).mp hi)
  · exact hs.mono fun _ hn i hi => (hn i).mpr (interior_subset hi)

theorem RegularRecord.of_sweep (hU : IsBounded U) (hΓ : CurveCover (frontier U))
    (ha : Tendsto a atTop (𝓝 0)) (ω : Circle × ℂ)
    (hs : ∀ᶠ n in atTop, ∀ i, i ∈ S n ↔ a n • Sweep.position ω i ∈ U) :
    RegularRecord a S := by
  let f := planeMotion ω.1 0
  have hL : LipschitzWith 1 f.symm := (Entropy.Planar.Patch.planeMotion_lipschitz ω.1 0).2
  have hu : IsBounded (f ⁻¹' U) := by
    rw [← f.image_symm]
    exact hL.isBounded_image hU
  have ht : Tendsto (fun n => a n • ω.2) atTop (𝓝 0) := by
    simpa only [zero_smul] using ha.smul_const ω.2
  refine RegularRecord.of_shifted hu (Entropy.Planar.Patch.cover_preimage hL hΓ) ht ?_
  filter_upwards [hs] with n hn
  intro i
  rw [hn, mem_preimage]
  change _ ↔ rotation ω.1 (planarPoint (a n) i + a n • ω.2) - 0 ∈ U
  simp [planarPoint, Sweep.position, mul_add, mul_left_comm]

end UniqueCFT.StripWindow.Likelihood
end
