module

public import UniqueCFT.Analysis.Modular.Inclusion.Edge
public import UniqueCFT.Analysis.Modular.Inclusion.Uniform
import Mathlib.Tactic.Linarith

/-!
# Removing the low cutoffs at either boundary

The estimate uses norm-continuity of each orbit of the original
unitaries, with no operator-norm convergence assumption.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Filter Borchers
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M N : StandardSubspace E)

theorem bottom_iso (t : ℝ) : Isometry (bottom M N t) :=
  (motion N (-t)).isometry.comp (motion M t).isometry

theorem upper_iso (t : ℝ) : Isometry (upper M N t) :=
  (polar N).isometry.comp ((bottom_iso M N t).comp (polar M).isometry)

theorem continuous_bottom (x : E) : Continuous (fun t => bottom M N t x) := by
  unfold bottom
  have hc : Continuous (fun t : ℝ => (-t, motion M t x)) :=
    continuous_id.neg.prodMk (motion_continuous M x)
  simpa only [Function.comp_def] using (motion_joint N).comp hc

theorem continuous_upper (x : E) : Continuous (fun t => upper M N t x) :=
  (polar N).continuous.comp (continuous_bottom M N (polar M x))

theorem low_dist (n : ℕ) (x y : E) : dist (low M n x) (low M n y) ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact low_contract M n _

theorem low_local {u : ℝ → E → E} (x : E)
    (hc : Continuous (fun t => u t x)) (hi : ∀ t, Isometry (u t)) :
    TendstoLocallyUniformly (fun n t => low N n (u t (low M n x))) (fun t => u t x) atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε t
  let d := ε/4
  have hd : 0 < d := by unfold d; linarith
  refine ⟨{s | dist (u s x) (u t x) < d}, Metric.tendsto_nhds.mp (hc.tendsto t) d hd, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (low_tendsto N (u t x)) d hd,
    Metric.tendsto_nhds.mp (low_tendsto M x) d hd] with n hn hm
  intro s hs
  change dist (u s x) (u t x) < d at hs
  have ht := dist_triangle (u s x) (u t x) (low N n (u s (low M n x)))
  have hu := dist_triangle (u t x) (low N n (u t x)) (low N n (u s (low M n x)))
  have hw := low_dist N n (u t x) (u s (low M n x))
  have hv := dist_triangle (u t x) (u s x) (u s (low M n x))
  rw [(hi s).dist_eq, dist_comm (u t x) (u s x), dist_comm x] at hv
  rw [dist_comm (u t x) (low N n (u t x))] at hu
  unfold d at *
  linarith only [hs, hn, hm, ht, hu, hw, hv]

theorem lower_local (x : E) :
    TendstoLocallyUniformly (fun n (t : ℝ) => relative M N n t x) (fun t => bottom M N t x)
      atTop := by
  simp only [relative_bottom]
  exact low_local M N.symplComp x (continuous_bottom M N x) (bottom_iso M N)

variable {M N}

theorem upper_local (h : N.toClosedSubmodule ≤ M.toClosedSubmodule) (x : E) :
    TendstoLocallyUniformly (fun n (t : ℝ) => relative M N n (t + π * I) x)
      (fun t => upper M N t x) atTop := by
  simp only [relative_upper h]
  exact low_local M N.symplComp x (continuous_upper M N x) (upper_iso M N)

theorem relative_contract (h : N.toClosedSubmodule ≤ M.toClosedSubmodule) (n : ℕ)
    (z : ℂ) (hz : z ∈ strip) (x : E) : ‖relative M N n z x‖ ≤ ‖x‖ := by
  apply strip_bound ((relative_diff M N n).clm_apply (differentiable_const x)) _ _ _ hz
  · obtain ⟨C, hc⟩ := relative_bound M N n
    exact ⟨C*‖x‖, fun w hw => (relative M N n w).le_of_opNorm_le (hc w hw) _⟩
  · intro t
    rw [relative_bottom]
    refine (low_contract _ _ _).trans ?_
    simp only [bottom, LinearIsometry.norm_map]
    exact low_contract M n x
  · intro t
    rw [relative_upper h]
    refine (low_contract _ _ _).trans ?_
    simp only [upper, bottom, LinearIsometry.norm_map]
    exact low_contract M n x

theorem relative_cauchy (h : N.toClosedSubmodule ≤ M.toClosedSubmodule) (x : E) :
    UniformCauchySeqOn (fun n z => damp z • relative M N n z x) atTop strip :=
  damped_cauchy (fun n => (relative_diff M N n).clm_apply (differentiable_const x))
    (fun n z hz => relative_contract h n z hz x) (lower_local M N x) (upper_local h x)

end UniqueCFT.Modular.Inclusion
end
