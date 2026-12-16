module

public import UniqueCFT.Entropy.Inner.Polygon.Null
public import UniqueCFT.Entropy.Inner.Polygon.Root
import Mathlib.Tactic.Linarith

/-! A moving root with a fixed conditioning window. Off the exceptional
orientations where another site lies on the boundary, the environment
is locally constant. This suffices even at roots on the moving arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Real Geometry.Polygon
open scoped Topology

variable {S : Finset Site → ℝ} {A : Set ℂ} {z : ℂ} {M l r θ : ℝ} {n : ℕ}

private theorem stable_membership (hz : z ∉ frontier A) :
    ∀ᶠ w in 𝓝 z, w ∈ A ↔ z ∈ A := by
  by_cases h : z ∈ A
  · filter_upwards [mem_interior_iff_mem_nhds.mp
      ((mem_interior_iff_notMem_frontier h).mpr hz)] with w hw
    exact iff_of_true hw h
  have he : z ∈ (closure A)ᶜ := fun hx => hz ⟨hx,fun hu => h (interior_subset hu)⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with w hw
  exact iff_of_false (fun hx => hw (subset_closure hx)) h

private theorem stable_environment (ha : Window A) (a : Circle)
    (hz : ∀ i : Site, i ≠ 0 → z + rotation a (embed i) ∉ frontier A) :
    ∀ᶠ w in 𝓝 z, Repair.environment A a w = Repair.environment A a z := by
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  let T := Sweep.box (R + (‖z‖ + 1))
  have hs (w : ℂ) (hw : ‖w‖ ≤ ‖z‖ + 1) : Repair.environment A a w ⊆ T := by
    intro i hi
    have hu := (Repair.mem_env ha _ _ _).mp hi
    have hv := norm_sub_le (w + rotation a (embed i)) w
    rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map] at hv
    exact mem_box_of_norm_le (hv.trans (add_le_add (hR _ hu.2) hw))
  have ht : ∀ᶠ w in 𝓝 z, ∀ i ∈ T,
      i ∈ Repair.environment A a w ↔ i ∈ Repair.environment A a z := by
    refine (eventually_all_finset T).mpr fun i _ => ?_
    by_cases hi : i = 0
    · simp only [Repair.mem_env ha, hi, ne_eq, not_true_eq_false, false_and,
        iff_self, eventually_true]
    filter_upwards [(tendsto_id (x := 𝓝 z) |>.add_const (rotation a (embed i))).eventually
      (stable_membership (hz i hi))] with w hw
    rw [Repair.mem_env ha, Repair.mem_env ha]
    exact and_congr_right fun _ => hw
  filter_upwards [ht, (tendsto_id (x := 𝓝 z)).norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with w hh hw
  ext i
  exact ⟨fun hi => (hh i (hs w (le_of_lt hw) hi)).mp hi,
    fun hi => (hh i (hs z (lt_add_one _).le hi)).mpr hi⟩

theorem rootCost_continuousAt (h : StripEntropy S M) (ha : Window A)
    (hz : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → z + rotation a (embed i) ∉ frontier A) :
    ContinuousAt (rootCost S A) z := by
  rw [funext (rootCost_eq_pressure h.submod h.site ha)]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun w a => Repair.score S A a w)
    (f := fun a => Repair.score S A a z) (μ := orientation) (fun _ => M)
  · refine .of_forall fun w => ?_
    exact ((Repair.measurable_score S ha).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact Repair.score_bound h.site _ _ _
  · exact integrable_const _
  · filter_upwards [hz] with a hi
    exact tendsto_const_nhds.congr' ((stable_environment ha a hi).mono
      fun _ he => congrArg (increment S 0) he.symm)

theorem rootCost_continuous_arc (h : StripEntropy S M) (hn : 2 ≤ n) (hl : 0 ≤ l)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 (turn n)) :
    ContinuousAt (rootCost S (rounded n l r)) (capPoint r 0 θ) := by
  have hz : 0 < (capPoint r 0 θ).im :=
    mul_pos hr (cos_pos_of_mem_Ioo ⟨by linarith only [hθ.1,pi_pos],
      hθ.2.trans_le (turn_half hn).2⟩)
  apply rootCost_continuousAt h (window_rounded _ _ _)
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · exact .of_forall fun _ hh => (hh hi).elim
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have he := (finite_frontier (by omega : 0 < n) hl hr hz hw).measure_zero orientation
  rw [ae_iff]
  simpa only [hi, ne_eq, not_false_eq_true, true_implies, not_not,
    add_comm (capPoint _ _ _)] using he

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
