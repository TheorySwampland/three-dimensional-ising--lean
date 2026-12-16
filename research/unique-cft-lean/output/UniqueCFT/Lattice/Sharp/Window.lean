module

public import UniqueCFT.Lattice.Sharp.WindowTest
import UniqueCFT.Observation.CellCovariance

/-!
# Smooth local approximation uniform in the mesh

Every half-open physical observation tile has a single smooth test which
approximates its magnetic integral on all sufficiently fine lattices.
The chosen test is supported inside the tile.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

private theorem exists_margin {C ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∃ u : ℝ, 0 < u ∧ u < h / 2 ∧ C * (h^3 - (h - 2*u)^3) < ε^2 := by
  let f := fun u : ℝ => C * (h^3 - (h - 2*u)^3)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 < ε^2 := by simpa [f] using pow_pos hε 2
  have hu : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < h / 2 ∧ f u < ε^2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (half_pos hh) : ∀ᶠ u in 𝓝 (0 : ℝ), u < h / 2).and
        ((hc.tendsto 0).eventually_lt_const he))
  have hp : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  exact (hp.and hu).exists

theorem continuous_windowSpin (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (T : Finset Site) : Continuous (windowSpin ν p a T) :=
  (continuous_finsetSum T fun i _ => continuous_spinValue i).const_mul _

theorem exists_tile_test_sq (ν : CriticalState) (p : NormalizationTest) {h : ℝ}
    (hh : 0 < h) (k : Site) {ε : ℝ} (he : 0 < ε) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ {x | translationSite h x = k} ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∫ σ, (windowSpin ν p a (tile a h k) σ - normalizedMagnetization ν p a σ g)^2
          ∂ν.val.toMeasure) ≤ ε^2 := by
  obtain ⟨C, _, hC⟩ := exists_window_moment_right ν p (add_pos hh hh)
  obtain ⟨u, hu, hs, hu'⟩ := exists_margin (C := C) he hh
  obtain ⟨g, hg, hsub, hb, hone⟩ := exists_core_test hh hu hs k
  have ht := ((tendsto_collar_count hh hu hs k).const_mul C).eventually_lt_const hu'
  refine ⟨g, hg, hsub, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC, ht] with a ha hT ht'
  change 0 < a at ha
  let T := tile a h k \ coreSites a h u k
  have hd (i : Site) (hi : i ∈ T) (j : Site) (hj : j ∈ T) :
      dist (latticePoint a i) (latticePoint a j) ≤ h + h :=
    (dist_triangle_right _ _ (latticePoint h k)).trans
      (add_le_add (cube_close ha hh (Finset.sdiff_subset hi))
        (cube_close ha hh (Finset.sdiff_subset hj)))
  have hw (i : Site) (_ : i ∈ T) : |1 - g (latticePoint a i)| ≤ 1 := by
    obtain ⟨hl, hr⟩ := hb (latticePoint a i)
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    exact sub_le_self _ hl
  simp_rw [tile_discrepancy ν p ha hh hu hsub (hone a ha)]
  exact (hT T hd (fun i => 1 - g (latticePoint a i)) hw).trans
    ((mul_assoc C _ _).trans_le ht'.le)

/-- The same probe works for every sequence of positive meshes tending
to zero, independently of the choice of limiting field law. -/
theorem exists_tile_test (ν : CriticalState) (p : NormalizationTest) {h : ℝ}
    (hh : 0 < h) (k : Site) {ε : ℝ} (he : 0 < ε) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ {x | translationSite h x = k} ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∫ σ, |windowSpin ν p a (tile a h k) σ - normalizedMagnetization ν p a σ g|
          ∂ν.val.toMeasure) ≤ ε := by
  obtain ⟨g, hg, hsub, hbound⟩ := exists_tile_test_sq ν p hh k he
  refine ⟨g, hg, hsub, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbound] with a ha h'
  have hc : Continuous (fun σ =>
      windowSpin ν p a (tile a h k) σ - normalizedMagnetization ν p a σ g) := by
    simp_rw [normalized_on_tile ν p ha hh hsub]
    exact (continuous_windowSpin _ _ _ _).sub
      ((continuous_finsetSum _ fun i _ => (continuous_spinValue i).const_mul _).const_mul _)
  exact Observation.integral_abs_le_of_sq
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))) he.le h'

end UniqueCFT.Sharp

end
