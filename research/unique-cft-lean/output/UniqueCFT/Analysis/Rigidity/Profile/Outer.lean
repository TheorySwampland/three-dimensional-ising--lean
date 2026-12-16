module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Away from the removed collisions the moving weight is locally
constant at infinity. The weighted separated kernel extends by zero
through the collision locus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter MeasureTheory
open scoped Topology

variable {ι V : Type*} [Fintype ι] {χ ζ : Vector → ℝ} {r s ε : ℝ} {x : Config ι}

theorem Cutoff.exterior_one (h : Cutoff χ r) (he : 0 < ε)
    {z : Vector} (hz : ‖x‖ + r * ε < ‖z‖) : exterior χ x ε z = 1 := by
  unfold exterior
  suffices ∑ i, χ (ε⁻¹ • (z-place x i)) = 0 by rw [this,sub_zero]
  refine Finset.sum_eq_zero fun i _ => h.far he ?_
  have hp := place_norm_le x i
  linarith only [hz,hp,norm_le_norm_sub_add z (place x i)]

theorem Cutoff.bounded (h : Cutoff χ r) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖χ z‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  exact ⟨M,(norm_nonneg _).trans (hM 0),hM⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Vector → V}

theorem Cutoff.compact_weight (h : Cutoff ζ s) (hf : Continuous F)
    {S : ℝ} (hS : 0 < S) : Integrable (fun z => ζ (S⁻¹ • z) • F z) := by
  have hc : Continuous (fun z : Vector => ζ (S⁻¹ • z)) :=
    h.smooth.continuous.comp (by fun_prop)
  refine (hc.smul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (s*S)) ?_)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h' => hz ?_
  change ζ (S⁻¹ • z) • F z = 0
  rw [h.far hS h',zero_smul]

variable [DecidableEq ι] [Nontrivial ι] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.exterior_continuous (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (he : 0 < ε) (hx : (r+1)*ε ≤ (separation ι).val x) :
    Continuous (fun z => exterior χ x ε z • kernel b C f (extend x z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let δ := separation (Option ι)
  by_cases hz : ε ≤ δ.val (extend x z)
  · have hu : extend x z ∈ δ.region := he.trans_le hz
    exact (hχ.smooth_exterior x ε).continuous.continuousAt.smul
      ((h.smooth.continuousOn.continuousAt (δ.region_open.mem_nhds hu)).comp
        (continuous_extend x).continuousAt)
  refine (continuousAt_const (y := (0:V))).congr ?_
  have hc : Continuous (fun y => δ.val (extend x y)) := δ.continuous.comp (continuous_extend x)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hz))] with y hy
  have ha : exterior χ x ε y = 0 := not_ne_iff.mp fun h' =>
    (not_le_of_gt hy) (hχ.exterior_dist he hx h')
  rw [ha,zero_smul]

end UniqueCFT.Rigidity.Profile
end
