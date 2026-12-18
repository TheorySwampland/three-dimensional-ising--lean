module

public import StressTensor.Local.Support.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Projection onto a varying set of cells. A single smooth test
approximates the interior vector and the projected data at all sufficiently
fine meshes. The physical orthogonal projections converge strongly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} {L : ℕ} {R : ℝ}

theorem Fits.outer_support (h : Fits s D R) (hs : Tendsto s atTop atTop)
    (hD : ∀ n, D n ⊆ Grid.Box (s n) L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z : Affine.Space (D n), ∀ᵐ x ∂volume, R + δ < ‖x‖ →
      Grid.siteLift (s n) L (embed (hD n) z) x = 0 := by
  have hm := (Fourier.mesh.mono_right nhdsWithin_le_nhds).comp hs
  filter_upwards [h (δ/2) (half_pos hδ), hs.eventually (eventually_gt_atTop 0),
    hm.eventually_le_const (half_pos hδ)] with n hn hsn hmesh z
  filter_upwards [Grid.siteLift_ae (s n) L hsn (embed (hD n) z)] with x hx hfar
  have he : (Grid.grid (s n)).site x ∉ D n := by
    intro hi
    have hk := (hn _).2 hi
    have hd := (Fourier.near hsn x).trans hmesh
    rw [norm_sub_rev] at hd
    have ht := norm_le_norm_sub_add x
      (latticePoint (s n:ℝ)⁻¹ ((Grid.grid (s n)).site x))
    linarith only [hk, hd, ht, hfar]
  rw [hx]
  split
  · rw [embed_apply, extension, dite_eq_right he, mul_zero]
  · rfl

theorem moving_pair (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hR : R ≤ (L:ℝ)) (h : Fits s D R) (v : Grid.Physical) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : RealTest, tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R} ∧
      ∀ᶠ n in atTop, dist (project ((Grid.siteLift (s n) L).comp (embed (hD n))) v)
        (sample (s n) (D n) φ) ≤ ε ∧
        dist (Grid.siteLift (s n) L (embed (hD n) (sample (s n) (D n) φ))) (inside R v) ≤ ε := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Point 2))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have ht : 0 < ε/3 := by positivity
  obtain ⟨ψ,hψ⟩ := hd.exists_dist_lt v ht
  have hm := Fourier.mesh.mono_right nhdsWithin_le_nhds
  obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop 0).and
    (((band_limit R ψ).comp hm).eventually_le_const ht)).exists
  have hk' : 0 < (k:ℝ)⁻¹ := by positivity
  obtain ⟨φ,hφ,h₁,h₂⟩ := trim ψ R hk'
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h.outer_support hs hD hk',
    Metric.tendsto_nhds.mp (h.lift_limit hs hD hR hφ) _ ht] with n hn hn'
  let U := (Grid.siteLift (s n) L).comp (embed (hD n))
  let x := sample (s n) (D n) φ
  have hsamp : dist (U x) (φ.toLp 2 volume) ≤ ε/3 := hn'.le
  constructor
  · have ha : dist (project U v) (project U (ψ.toLp 2 volume)) ≤ ε/3 :=
      (project_dist U _ _).trans hψ.le
    have hproj : dist (project U (ψ.toLp 2 volume)) (project U (φ.toLp 2 volume)) ≤ ε/3 :=
      (projection_bound U hn h₁ h₂).trans hb
    have hc : dist (project U (φ.toLp 2 volume)) x ≤ ε/3 := by
      have he := project_dist U (U x) (φ.toLp 2 volume)
      rw [project_apply, dist_comm x] at he
      exact he.trans hsamp
    exact (dist_triangle _ _ _).trans ((add_le_add ha
      ((dist_triangle _ _ _).trans (add_le_add hproj hc))).trans (by linarith))
  · have ha : dist (inside R (ψ.toLp 2 volume)) (inside R v) ≤ ε/3 := by
      rw [dist_comm]
      exact (clip_dist _ _ _ _).trans hψ.le
    have hc : dist (φ.toLp 2 volume) (inside R (ψ.toLp 2 volume)) ≤ ε/3 := by
      rw [dist_comm]
      exact (inside_bound hk' hφ h₁ h₂).trans hb
    exact (dist_triangle _ _ _).trans ((add_le_add hsamp
      ((dist_triangle _ _ _).trans (add_le_add hc ha))).trans (by linarith))

theorem moving_approx (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hR : R ≤ (L:ℝ)) (h : Fits s D R) (v : Grid.Physical) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : RealTest, tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R} ∧
      ∀ᶠ n in atTop, dist (project ((Grid.siteLift (s n) L).comp (embed (hD n))) v)
        (sample (s n) (D n) φ) ≤ ε := by
  obtain ⟨φ,hφ,hp⟩ := moving_pair hs hD hR h v ε hε
  exact ⟨φ,hφ,hp.mono fun _ hn => hn.1⟩

theorem moving_limit (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hR : R ≤ (L:ℝ)) (h : Fits s D R) (v : Grid.Physical) :
    Tendsto (fun n => Grid.siteLift (s n) L (embed (hD n)
      (project ((Grid.siteLift (s n) L).comp (embed (hD n))) v))) atTop (𝓝 (inside R v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨φ,_,hp⟩ := moving_pair hs hD hR h v (ε/3) (by positivity)
  filter_upwards [hp] with n hn
  refine (dist_triangle _ _ _).trans_lt ((add_le_add ?_ hn.2).trans_lt
    (show ε/3 + ε/3 < ε by linarith))
  rw [(Grid.siteLift (s n) L).isometry.dist_eq, (embed (hD n)).isometry.dist_eq]
  exact hn.1

end StressTensor.Local.Support
end
