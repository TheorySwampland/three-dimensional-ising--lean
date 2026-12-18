module

public import StressTensor.Local.Support.Moving
import Mathlib.Tactic.Linarith

/-! Consequences for a fixed cube and for varying physical input vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology RealInnerProductSpace

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} {L : ℕ} {R : ℝ}

theorem inside_norm_sq (R : ℝ) (v : Grid.Physical) :
    ‖inside R v‖^2 = ∫ x in {x | ‖x‖ < R}, (v x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [inside_ae R v] with x hx
  rw [Real.inner_apply,hx]
  by_cases h : x ∈ {x : Point 2 | ‖x‖ < R}
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, sq]
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

theorem moving_norm_limit (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hR : R ≤ (L:ℝ)) (h : Fits s D R) (v : Grid.Physical) :
    Tendsto (fun n => ‖project ((Grid.siteLift (s n) L).comp (embed (hD n))) v‖)
      atTop (𝓝 ‖inside R v‖) := by
  simpa only [LinearIsometry.norm_map] using (moving_limit hs hD hR h v).norm

theorem moving_vectors (hs : Tendsto s atTop atTop) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hR : R ≤ (L:ℝ)) (h : Fits s D R) {v : Grid.Physical} {w : ℕ → Grid.Physical}
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => Grid.siteLift (s n) L (embed (hD n)
      (project ((Grid.siteLift (s n) L).comp (embed (hD n))) (w n))))
      atTop (𝓝 (inside R v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hw _ (half_pos hε),
    Metric.tendsto_nhds.mp (moving_limit hs hD hR h v) _ (half_pos hε)] with n hw' hv
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ hv).trans_eq (add_halves ε))
  rw [(Grid.siteLift (s n) L).isometry.dist_eq, (embed (hD n)).isometry.dist_eq]
  exact (project_dist _ _ _).trans_lt hw'

theorem fits_grid (hs : Tendsto s atTop atTop) (M : ℕ) :
    Fits s (fun n => Grid.Box (s n) M) M := by
  intro δ hδ
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn i
  rw [Grid.mem_box hn, Grid.mesh_eq _ hn]
  exact ⟨fun h => h.trans (sub_le_self _ hδ.le), fun h => h.trans (le_add_of_nonneg_right hδ.le)⟩

theorem fixed_limit (M : ℕ) (v : Grid.Physical) :
    Tendsto (fun n => Grid.siteLift n M (project (Grid.siteLift n M) v))
      atTop (𝓝 (inside M v)) := by
  have hD (n : ℕ) : Grid.Box n M ⊆ Grid.Box n M := Finset.Subset.refl _
  have he (n : ℕ) (x : Affine.Space (Grid.Box n M)) : embed (hD n) x = x := by
    ext i
    rw [embed_apply, extension_apply]
  have ha (n : ℕ) : (Grid.siteLift n M).comp (embed (hD n)) = Grid.siteLift n M := by
    apply LinearIsometry.ext
    intro x
    exact congrArg (Grid.siteLift n M) (he n x)
  simpa only [id, ha, he] using moving_limit (s := id) (D := fun n => Grid.Box n M)
    tendsto_id hD le_rfl (fits_grid tendsto_id M) v

theorem fixed_norm_limit (M : ℕ) (v : Grid.Physical) :
    Tendsto (fun n => ‖project (Grid.siteLift n M) v‖) atTop (𝓝 ‖inside M v‖) := by
  simpa only [LinearIsometry.norm_map] using (fixed_limit M v).norm

end StressTensor.Local.Support
end
