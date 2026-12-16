module

public import UniqueCFT.Lattice.Sharp.WindowMoment
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import NonzeroQFT.Magnetization

/-!
# Smooth tests supported inside one half-open observation tile

Shrink the tile by a fixed positive physical margin. A smooth test is one
on the smaller cube and zero off the open tile. The exact discrepancy on
the lattice is a signed sum on the discarded collar alone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory Metric QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite rawMagnetization_apply_eq_tsum)
open scoped Topology

/-- Lattice sites of the tile after removing a margin u from each face. -/
def coreSites (a h u : ℝ) (k : Site) :=
  cubeSites a (h - 2 * u) (fun i => latticePoint h k i + u)

variable {a h u : ℝ} {k : Site}

theorem coreSites_subset (ha : 0 < a) (hu : 0 < u) :
    coreSites a h u k ⊆ tile a h k := by
  intro i hi
  apply (mem_cubeSites ha).mpr
  intro d
  obtain ⟨hl, hr⟩ := (mem_cubeSites ha).mp hi d
  constructor <;> linarith

theorem exists_core_test (hh : 0 < h) (hu : 0 < u) (hs : u < h / 2) (k : Site) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ {x | translationSite h x = k} ∧
      (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ a : ℝ, 0 < a →
      ∀ i ∈ coreSites a h u k, g (latticePoint a i) = 1 := by
  let z : Position := fun d => latticePoint h k d + h / 2
  let b : ContDiffBump z := ⟨h / 2 - u, h / 2 - u / 2, by linarith, by linarith⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport, ?_,
    fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
  · change tsupport ⇑b ⊆ _
    rw [b.tsupport_eq]
    intro x hx
    have hx' := (dist_pi_le_iff b.rOut_pos.le).mp (mem_closedBall.mp hx)
    change translationSite h x = k
    funext d
    change ⌊x d / h⌋ = k d
    rw [Int.floor_eq_iff, le_div_iff₀' hh, div_lt_iff₀' hh, mul_add, mul_one]
    have hd := hx' d
    rw [Real.dist_eq] at hd
    change |x d - (h * (k d : ℝ) + h / 2)| ≤ h / 2 - u / 2 at hd
    constructor <;> linarith [abs_le.mp hd]
  · intro a ha i hi
    apply b.one_of_mem_closedBall
    refine mem_closedBall.mpr ((dist_pi_le_iff b.rIn_pos.le).mpr fun d => ?_)
    obtain ⟨hl, hr⟩ := (mem_cubeSites ha).mp hi d
    rw [Real.dist_eq, abs_le]
    change -(h / 2 - u) ≤ latticePoint a i d - (latticePoint h k d + h / 2) ∧
      latticePoint a i d - (latticePoint h k d + h / 2) ≤ h / 2 - u
    constructor <;> linarith

theorem normalized_on_tile (ν : CriticalState) (p : NormalizationTest)
    (ha : 0 < a) (hh : 0 < h) {g : RealTest}
    (hg : tsupport ⇑g ⊆ {x | translationSite h x = k}) (σ : SpinConfiguration) :
    normalizedMagnetization ν p a σ g =
      a^3 / normalization ν p a * ∑ i ∈ tile a h k, g (latticePoint a i) * spinValue σ i := by
  change (normalization ν p a)⁻¹ * rawMagnetization a σ g = _
  have he : rawMagnetization a σ g =
      ∑' i, a^3 * spinValue σ i * g (latticePoint a i) := rawMagnetization_apply_eq_tsum ha σ g
  rw [he, tsum_eq_sum (s := tile a h k)]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i hi
    have h₀ : g (latticePoint a i) = 0 := by
      by_contra hn
      exact hi ((mem_tile ha hh).mpr (hg (subset_tsupport _ hn)))
    rw [h₀, mul_zero]

theorem tile_discrepancy (ν : CriticalState) (p : NormalizationTest)
    (ha : 0 < a) (hh : 0 < h) (hu : 0 < u) {g : RealTest}
    (hg : tsupport ⇑g ⊆ {x | translationSite h x = k})
    (he : ∀ i ∈ coreSites a h u k, g (latticePoint a i) = 1) (σ : SpinConfiguration) :
    windowSpin ν p a (tile a h k) σ - normalizedMagnetization ν p a σ g =
      a^3 / normalization ν p a * ∑ i ∈ tile a h k \ coreSites a h u k,
        (1 - g (latticePoint a i)) * spinValue σ i := by
  rw [windowSpin, normalized_on_tile ν p ha hh hg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_sdiff (coreSites_subset ha hu)]
  have hz : (∑ i ∈ coreSites a h u k, (spinValue σ i - g (latticePoint a i) * spinValue σ i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [he i hi, one_mul, sub_self]
  rw [hz, add_zero]
  simp only [sub_mul, one_mul]

theorem tendsto_collar_count (hh : 0 < h) (hu : 0 < u) (hs : u < h / 2) (k : Site) :
    Tendsto (fun a : ℝ => a ^ 3 * ((tile a h k \ coreSites a h u k).card : ℝ))
      (𝓝[>] 0) (𝓝 (h ^ 3 - (h - 2 * u)^3)) := by
  refine ((tendsto_cube_count_right hh (latticePoint h k)).sub
    (tendsto_cube_count_right (show 0 < h - 2 * u by linarith)
      (fun i => latticePoint h k i + u))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hsub := coreSites_subset (a := a) (h := h) (k := k) ha hu
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), mul_sub]
  rfl

end UniqueCFT.Sharp

end
