module

public import UniqueCFT.Entropy.Inner.Polygon.Front
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The finite back extension with displacements from -1/δ to -δ
exhausts the full open continuation. Every finite conditioning set
appears for all sufficiently small positive δ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M : ℝ} {A : Set ℂ}

private theorem lower_le_observed (hb : SiteBound S M) (K : Set Site) (W : Finset Site) :
    lower S K ≤ increment S 0 (observed K W) := by
  refine ciInf_le ⟨-M, ?_⟩ W
  rintro _ ⟨U,rfl⟩
  exact (abs_le.mp (hb 0 (observed K U))).1

theorem lower_exhaust (h : Submodular S) (hb : SiteBound S M)
    {U : ℝ → Set Site} {K : Set Site} (hu : ∀ t, 0 < t → U t ⊆ K)
    (hk : ∀ i ∈ K, ∀ᶠ δ in 𝓝[>] (0:ℝ), i ∈ U δ) :
    Tendsto (fun δ => lower S (U δ)) (𝓝[>] (0:ℝ)) (𝓝 (lower S K)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hx.trans_le (lower_antitone h hb (hu t ht))
  intro x hx
  obtain ⟨W,hW⟩ := ((tendsto_lower h hb K).eventually_lt_const hx).exists
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i ∈ observed K W, i ∈ U δ :=
    (eventually_all_finset _).mpr fun i hi => hk i ((mem_observed _ _ _).mp hi).2
  filter_upwards [he] with δ hδ
  have hh : observed K W ⊆ observed (U δ) W := by
    intro i hi
    exact (mem_observed _ _ _).mpr ⟨((mem_observed _ _ _).mp hi).1,hδ _ hi⟩
  exact (lower_le_observed hb _ _).trans_lt
    ((h.increment_antitone hh (observed_ne _ _)).trans_lt hW)

theorem rootCost_tendsto (hb : SiteBound S M) {B : ℝ → Set ℂ} (z : ℂ)
    (hm : ∀ δ, MeasurableSet (B δ))
    (ha : ∀ᵐ a ∂orientation, Tendsto (fun δ => lower S (condition (B δ) z a))
      (𝓝[>] (0:ℝ)) (𝓝 (lower S (condition A z a)))) :
    Tendsto (fun δ => rootCost S (B δ) z) (𝓝[>] (0:ℝ)) (𝓝 (rootCost S A z)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun δ a => lower S (condition (B δ) z a)) (μ := orientation) (fun _ => M)
  · exact .of_forall fun δ => (integrable_lower hb (hm δ) z).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact lower_bound hb _
  · exact integrable_const _
  · exact ha

theorem reach_mem (ho : IsOpen A) {z : ℂ} (hz : z ∈ leftReach A) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), z ∈ extend A (-δ⁻¹) (-δ) := by
  obtain ⟨x,hx,hz⟩ := hz
  have hm : ∀ᶠ t : ℝ in 𝓝[<] x, z - (t:ℂ) ∈ A :=
    ((show Continuous (fun t : ℝ => z - (t:ℂ)) from
      continuous_const.sub Complex.continuous_ofReal).continuousWithinAt.tendsto)
      (ho.mem_nhds hz)
  obtain ⟨t,ht,ht'⟩ := (hm.and self_mem_nhdsWithin).exists
  have ht₀ := (show t < x from ht').trans_le hx
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (-t)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr ht₀))] with δ hδ hδ'
  exact ⟨t,⟨by linarith,by linarith⟩,ht⟩

theorem rootCost_reach (h : StripEntropy S M) (ho : IsOpen A) (z : ℂ) :
    Tendsto (fun δ => rootCost S (extend A (-δ⁻¹) (-δ)) z)
      (𝓝[>] (0:ℝ)) (𝓝 (rootCost S (leftReach A) z)) := by
  refine rootCost_tendsto h.site z (fun _ => (extend_open ho _ _).measurableSet)
    (.of_forall fun a => ?_)
  refine lower_exhaust h.submod h.site ?_ (fun _ hi => reach_mem ho hi)
  rintro δ hd i ⟨t,ht,hi⟩
  exact ⟨t,ht.2.trans (neg_nonpos.mpr hd.le),hi⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
