module

public import UniqueCFT.Geometry.Pulse.SliceCone
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! From horizontal disks to a spacelike time slice. A point of failure
of propagation minimizing oriented time in a compact causal slab gives
a smaller horizontal disk entirely inside the region of propagation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

/-- The closed causal shadow on any horizontal plane suffices. -/
def FromHorizontal (V : Set Point) : Prop :=
  ∀ p : Point, ∀ t : ℝ, (∀ z ∈ closedBall (position p) |time p - t|, atTime t z ∈ V) → p ∈ V

namespace Slice

variable (f : Slice) {p q : Point} {σ : ℝ}

/-- Every point not yet on the graph admits a horizontal backward
step. The new closed disk remains in the same oriented slab. -/
theorem slab_step (hσ : |σ| = 1) (hq : q ∈ f.slab σ p) (hne : q ∉ f.graph) :
    ∃ t : ℝ, σ * t < σ * time q ∧
      ∀ z ∈ closedBall (position q) |time q - t|, atTime t z ∈ f.slab σ p := by
  have hσ' : σ ≠ 0 := fun he => by simp [he] at hσ
  have hσ₂ : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hh : σ * f.height (position q) < σ * time q :=
    hq.2.lt_of_ne (fun he => hne (mul_left_cancel₀ hσ' he))
  let δ := (σ * time q - σ * f.height (position q)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hh)
  let t := time q - σ * δ
  have ht : σ * t = σ * time q - δ := by
    rw [show t = time q - σ * δ from rfl, mul_sub, ← mul_assoc, ← sq, hσ₂, one_mul]
  have hr : |time q - t| = δ := by
    rw [show t = time q - σ * δ from rfl, sub_sub_cancel, abs_mul, hσ, one_mul, abs_of_pos hδ]
  refine ⟨t, ht.trans_lt (sub_lt_self _ hδ), ?_⟩
  intro z hz
  rw [mem_closedBall, hr] at hz
  have hv := (f.signed_lip hσ z (position q)).trans (mul_le_of_le_one_left dist_nonneg
    (show (f.speed : ℝ) ≤ 1 from f.strict.le))
  change dist _ _ ≤ _ ∧ _ ≤ _
  rw [position_atTime, time_atTime, ht]
  constructor
  · linarith only [hq.1, hz, dist_triangle_right (position p) z (position q)]
  · dsimp only [δ] at hz ⊢
    linarith only [hv, hz]

theorem exists_slab (p : Point) : ∃ σ : ℝ, |σ| = 1 ∧ p ∈ f.slab σ p := by
  rcases le_total (f.height (position p)) (time p) with hp | hp
  · exact ⟨1, abs_one, by simpa [slab] using hp⟩
  · exact ⟨-1, by simp, by simpa [slab] using hp⟩

end Slice

theorem FromHorizontal.propagate {V : Set Point} (h : FromHorizontal V) (ho : IsOpen V)
    (f : Slice) {p : Point}
    (hbase : ∀ q ∈ f.graph, ¬spacelike p q → q ∈ V) : p ∈ V := by
  by_contra hp
  obtain ⟨σ, hσ, ht⟩ := f.exists_slab p
  have hk := (f.slab_compact hσ p).diff ho
  obtain ⟨q, hq, hmin⟩ := hk.exists_isMinOn ⟨p, ht, hp⟩
    (show ContinuousOn (fun x => σ * time x) _ from (continuous_const.mul continuous_time).continuousOn)
  have hne : q ∉ f.graph := fun hg => hq.2 (hbase q hg (f.slab_causal hσ hq.1))
  obtain ⟨t, hlt, hw⟩ := f.slab_step hσ hq.1 hne
  apply hq.2
  apply h q t
  intro z hz
  by_contra hn
  have he : σ * time q ≤ σ * time (atTime t z) := hmin ⟨hw z hz, hn⟩
  rw [time_atTime] at he
  exact hlt.not_ge he

end UniqueCFT.Geometry.Pulse
end
