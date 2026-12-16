module

public import UniqueCFT.Geometry.ArcVelocity

/-! Membership is locally constant away from the finite circle
boundaries. Under vertical magnification at the graph, membership of
the rotated region converges to a half-line with endpoint the velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.CapGraph

open Set Metric Filter Real
open scoped Topology

/-- The replacement edge lies in the indicated finite family of circles. -/
structure Supported (g : CapGraph) (C : Set (ℂ × ℝ)) : Prop where
  finite : C.Finite
  edge : ∀ x ∈ Icc 0 g.b, ∃ p ∈ C, dist (g.edge x) p.1 = p.2

variable {g : CapGraph} {C : Set (ℂ × ℝ)} {z : ℂ} {x : ℝ}

theorem Supported.stable (h : g.Supported C) (hn : ‖z‖ ≠ g.T)
    (hc : ∀ p ∈ C, dist z p.1 ≠ p.2) :
    ∀ᶠ w in 𝓝 z, w ∈ g.body ↔ z ∈ g.body := by
  have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < g.T ↔ ‖z‖ < g.T := by
    rcases hn.lt_or_gt with hu | hu
    · exact ((continuous_norm.tendsto z).eventually (gt_mem_nhds hu)).mono
        fun _ hw => iff_of_true hw hu
    exact ((continuous_norm.tendsto z).eventually (lt_mem_nhds hu)).mono
      fun _ hw => iff_of_false (le_of_lt hw).not_gt hu.not_gt
  rcases lt_or_ge z.re 0 with hu | hu
  · filter_upwards [hb, (Complex.continuous_re.tendsto z).eventually (gt_mem_nhds hu)] with w hw ht
    rw [g.outside (Or.inl (le_of_lt ht)), g.outside (Or.inl hu.le), hw]
  rcases lt_or_ge g.b z.re with hv | hv
  · filter_upwards [hb, (Complex.continuous_re.tendsto z).eventually (lt_mem_nhds hv)] with w hw ht
    rw [g.outside (Or.inr (le_of_lt ht)), g.outside (Or.inr hv.le), hw]
  rcases lt_or_ge z.im (g.T / 2) with hy | hy
  · filter_upwards [hb, (Complex.continuous_im.tendsto z).eventually (gt_mem_nhds hy)] with w hw ht
    rw [g.low ht, g.low hy, hw]
  have hs : z ∈ g.strip :=
    ⟨by rw [abs_of_nonneg hu]; linarith [g.short, g.pos], by linarith [g.pos]⟩
  have he : z.im ≠ g.height z.re := by
    intro ht
    obtain ⟨p, hp, hd⟩ := h.edge z.re ⟨hu, hv⟩
    have hz : g.edge z.re = z := Complex.ext rfl ht.symm
    rw [hz] at hd
    exact hc _ hp hd
  have hg := g.lip.continuous.comp Complex.continuous_re
  rcases he.lt_or_gt with ht | ht
  · filter_upwards [g.open_strip.mem_nhds hs,
      (isOpen_lt Complex.continuous_im hg).mem_nhds ht] with w hw hy'
    rw [g.on_strip hw, g.on_strip hs]
    exact iff_of_true hy' ht
  filter_upwards [g.open_strip.mem_nhds hs,
    (isOpen_lt hg Complex.continuous_im).mem_nhds ht] with w hw hy'
  rw [g.on_strip hw, g.on_strip hs]
  exact iff_of_false (le_of_lt hy').not_gt ht.not_gt

theorem on_edge (hx : |x| < g.T / 2) : g.edge x ∈ g.strip :=
  ⟨hx, (div_pos g.pos two_pos).trans_le (g.height_range hx.le).1⟩

/-- Exact limiting membership of a point at vertical offset h w. -/
theorem crossing (hx : |x| < g.T / 2) (hd : DifferentiableAt ℝ g.height x)
    {w : ℝ} (hw : w ≠ g.speed x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (g.offset x w h ∈ g.body ↔ w < 0) ∧
      (g.offset x w h ∈ g.moved h ↔ w < g.speed x) := by
  have ht := g.offset_limit x w
  have hs := g.open_strip.mem_nhds (on_edge hx)
  have hc := g.clearance_limit hd w
  have hh : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g.clearance x w h / h ↔ w < g.speed x := by
    rcases hw.lt_or_gt with hu | hu
    · exact (hc.eventually (lt_mem_nhds (sub_pos.mpr hu))).mono fun _ hf => iff_of_true hf hu
    exact (hc.eventually (gt_mem_nhds (sub_neg.mpr hu))).mono
      fun _ hf => iff_of_false (le_of_lt hf).not_gt hu.not_gt
  filter_upwards [self_mem_nhdsWithin, ht.eventually hs, (turn_limit ht).eventually hs, hh]
    with h (hp : 0 < h) hu hv he
  rw [g.on_strip hu, moved, mem_preimage, g.on_strip hv]
  rw [lt_div_iff₀ hp, zero_mul, clearance, sub_pos] at he
  refine ⟨?_, he⟩
  change g.height x + h * w < g.height x ↔ w < 0
  rw [add_lt_iff_neg_left]
  exact ⟨fun ht => lt_of_not_ge fun hw => ht.not_ge (mul_nonneg hp.le hw),
    fun hw => mul_neg_of_pos_of_neg hp hw⟩

end UniqueCFT.Geometry.CapGraph
end
