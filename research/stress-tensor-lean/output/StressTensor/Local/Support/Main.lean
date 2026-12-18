module

public import StressTensor.Local.Support.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate one physical vector by a single smooth test supported
strictly inside the observation cube, simultaneously at all fine scales. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

theorem approx {M : ℕ} (_hM : 0 < M) (v : Grid.Physical) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : RealTest, tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)} ∧
      ∀ᶠ s : ℕ in atTop,
        dist (project (Grid.siteLift s M) v) (Fourier.sample s M φ) ≤ ε := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Point 2))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨ψ,hψ⟩ := hd.exists_dist_lt v hε'
  have hm := Fourier.mesh.mono_right nhdsWithin_le_nhds
  obtain ⟨n,hn,h₀⟩ := ((eventually_gt_atTop 0).and
    (((shell_limit ψ M).comp hm).eventually_le_const (sq_pos_of_pos hε'))).exists
  have hn' : 0 < (n:ℝ)⁻¹ := by positivity
  obtain ⟨φ,hφ,h₁,h₂⟩ := trim ψ M hn'
  refine ⟨φ,hφ,?_⟩
  filter_upwards [eventually_gt_atTop 0, hm.eventually_le_const hn',
    Metric.tendsto_nhds.mp (Fourier.lift_tendsto hφ) _ hε'] with s hs hsn hlift
  let U := Grid.siteLift s M
  have ha : dist (project U v) (project U (ψ.toLp 2 volume)) ≤ ε/3 :=
    (project_dist U _ _).trans hψ.le
  have hb : dist (project U (ψ.toLp 2 volume)) (project U (φ.toLp 2 volume)) ≤ ε/3 :=
    (sq_le_sq₀ dist_nonneg hε'.le).mp ((projected_error hs hsn h₁ h₂).trans h₀)
  have hc : dist (project U (φ.toLp 2 volume)) (Fourier.sample s M φ) ≤ ε/3 := by
    have he := project_dist U (U (Fourier.sample s M φ)) (φ.toLp 2 volume)
    rw [project_apply, dist_comm (Fourier.sample s M φ)] at he
    exact he.trans hlift.le
  exact (dist_triangle _ _ _).trans ((add_le_add ha
    ((dist_triangle _ _ _).trans (add_le_add hb hc))).trans (by linarith))

end StressTensor.Local.Support
end
