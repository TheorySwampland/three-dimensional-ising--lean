module

public import UniqueCFT.Entropy.Inner.Polygon.Exhaust
public import UniqueCFT.Entropy.Inner.Polygon.Null
import Mathlib.Tactic.Linarith

/-! Stability of the original conditional entropy when a rounded polygon
is thickened from both sides by a short horizontal segment. At a fixed
upper-right cap root the other lattice sites have no boundary ties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M r l θ : ℝ} {A : Set ℂ} {z : ℂ} {n : ℕ}

private theorem eventually_extend_iff (hz : z ∉ frontier A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), z ∈ extend A (-δ) δ ↔ z ∈ A := by
  by_cases ha : z ∈ A
  · filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
    exact iff_of_true (subset_extend (neg_nonpos.mpr hd.le) hd.le A ha) ha
  have hh : z ∈ (closure A)ᶜ := fun he => hz ⟨he,fun hm => ha (interior_subset hm)⟩
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with δ hδ
  refine iff_of_false ?_ ha
  rintro ⟨u,hu,hm⟩
  refine hb (show z - (u:ℂ) ∈ ball z ε from ?_) (subset_closure hm)
  rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  exact (abs_le.mpr hu).trans_lt hδ

private theorem eventually_environment (ha : Window A) (ho : IsOpen A) (a : Circle)
    (hz : ∀ i : Site, i ≠ 0 → z + rotation a (embed i) ∉ frontier A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Repair.environment (extend A (-δ) δ) a z = Repair.environment A a z := by
  let B := extend A (-1) 1
  let W := Repair.environment B a z
  have hw := window_extend ha ho (-1) 1
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i ∈ W,
      z + rotation a (embed i) ∈ extend A (-δ) δ ↔ z + rotation a (embed i) ∈ A :=
    (eventually_all_finset W).mpr fun i hi =>
      eventually_extend_iff (hz i ((Repair.mem_env hw a z i).mp hi).1)
  filter_upwards [he, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with δ hδ (hd : 0 < δ) (h₁ : δ < 1)
  ext i
  rw [Repair.mem_env (window_extend ha ho _ _), Repair.mem_env ha]
  constructor
  · rintro ⟨hi,hu⟩
    have hi' : i ∈ W := (Repair.mem_env hw _ _ _).mpr
      ⟨hi,extend_mono (neg_le_neg h₁.le) h₁.le _ hu⟩
    exact ⟨hi,(hδ i hi').mp hu⟩
  · exact fun hx => ⟨hx.1,subset_extend (neg_nonpos.mpr hd.le) hd.le A hx.2⟩

theorem rootCost_thick (h : StripEntropy S M) (ha : Window A) (ho : IsOpen A)
    (hz : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → z + rotation a (embed i) ∉ frontier A) :
    Tendsto (fun δ => rootCost S (extend A (-δ) δ) z) (𝓝[>] (0:ℝ)) (𝓝 (rootCost S A z)) := by
  simp only [rootCost_eq_pressure h.submod h.site (window_extend ha ho _ _),
    rootCost_eq_pressure h.submod h.site ha]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun δ a => Repair.score S (extend A (-δ) δ) a z)
    (f := fun a => Repair.score S A a z) (μ := orientation) (fun _ => M)
  · refine .of_forall fun δ => ?_
    exact ((Repair.measurable_score S (window_extend ha ho _ _)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact Repair.score_bound h.site _ _ _
  · exact integrable_const _
  · filter_upwards [hz] with a hi
    exact tendsto_const_nhds.congr' ((eventually_environment ha ho a hi).mono
      fun _ he => congrArg (increment S 0) he.symm)

theorem rootCost_rounded (h : StripEntropy S M) (hn : 0 < n) (hl : 0 ≤ l)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π/2)) :
    Tendsto (fun δ => rootCost S (extend (rounded n l r) (-δ) δ) (capPoint r 0 θ))
      (𝓝[>] (0:ℝ)) (𝓝 (rootCost S (rounded n l r) (capPoint r 0 θ))) := by
  have hz : 0 < (capPoint r 0 θ).im :=
    mul_pos hr (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2⟩)
  apply rootCost_thick h (window_rounded _ _ _) (open_rounded _ _ _)
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · exact .of_forall fun _ hh => (hh hi).elim
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have he := (finite_frontier hn hl hr hz hw).measure_zero orientation
  rw [ae_iff]
  simpa only [hi, ne_eq, not_false_eq_true, true_implies, not_not, add_comm (capPoint _ _ _)] using he

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
