module

public import UniqueCFT.Analysis.Modular.Bisognano.Transform
public import OSReconstruction.SCV.DualCone
import Mathlib.Tactic.Positivity

/-!
# Uniform exponential bounds near the momentum cone

Thickening the cone by one unit costs at most the supremum for
momenta of norm two, on any compact strip window. No estimate uniform
in the real boost parameter is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ} {K S T : Set (Flat m)} {D : Set ℂ} {P : Phase m}

/-- The cutoff may be nonzero in this unit neighborhood. -/
def thickening (T : Set (Flat m)) := {p | Metric.infDist p T ≤ 1}

theorem cutoff_support (a : FixedConeCutoff T) : tsupport a.val ⊆ thickening T := by
  apply closure_minimal _ (isClosed_le (Metric.continuous_infDist_pt T) continuous_const)
  exact fun p hp => le_of_not_gt fun h => hp (a.support_bound p h)

theorem cutoff_value (a : FixedConeCutoff T) {p : Flat m} (hp : p ∈ T) : a.val p = 1 := by
  obtain ⟨ε,hε,he⟩ := a.one_on_neighborhood
  exact he _ (by rwa [Metric.infDist_zero_of_mem hp])

structure Control (P : Phase m) (D : Set ℂ) (K S : Set (Flat m)) : Prop where
  compact : IsCompact D
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ p ∈ S, ∀ x ∈ K, ‖P.plane z p x‖ ≤ C

theorem control_thickening (hd : IsCompact D) (hk : IsCompact K) (ht : T.Nonempty)
    (h : ∀ z ∈ D, ∀ p ∈ T, ∀ x ∈ K, (P.angle z p x).re ≤ 0) :
    Control P D K (thickening T) := by
  have hv := hd.prod ((isCompact_closedBall (0 : Flat m) 2).prod hk)
  obtain ⟨C,hC⟩ := hv.exists_bound_of_continuousOn P.plane_smooth.continuous.continuousOn
  refine ⟨hd,max C 0,le_max_right _ _,fun z hz p hp x hx => ?_⟩
  obtain ⟨q,hq,h₂⟩ := (Metric.infDist_lt_iff ht).mp
    ((show Metric.infDist p T ≤ 1 from hp).trans_lt (by norm_num : (1:ℝ)<2))
  have hw : p - q ∈ Metric.closedBall (0 : Flat m) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact h₂.le
  have he : P.plane z p x = P.plane z (p - q) x * P.plane z q x := by
    obtain ⟨L,hL⟩ := P.momentum z x
    rw [Phase.plane, Phase.plane, Phase.plane, ← exp_add, hL, hL, hL,
      map_sub, sub_add_cancel]
  have hu : ‖P.plane z q x‖ ≤ 1 := by
    rw [Phase.plane, norm_exp, Real.exp_le_one_iff]
    exact h z hz q hq x hx
  rw [he, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    ((hC (z,p-q,x) ⟨hz,hw,hx⟩).trans (le_max_left _ _))

theorem Control.transform_bound (h : Control P D K S)
    {g : Flat m → ℂ} (hg : Amplitude K g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ p ∈ S, ‖P.transform K g z p‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have hi : IntegrableOn (fun x => B * ‖g x‖) K :=
    (hg.smooth.continuous.norm.const_mul B).continuousOn.integrableOn_compact hg.compact
  refine ⟨∫ x in K, B * ‖g x‖, integral_nonneg (fun _ => mul_nonneg hB (norm_nonneg _)),
    fun z hz p hp => ?_⟩
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_mem hg.compact.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z hz p hp x hx) (norm_nonneg _)

end UniqueCFT.Modular.Bisognano
end
