module

public import UniqueCFT.Geometry.ArcGlue
public import UniqueCFT.Geometry.ArcSimple
public import UniqueCFT.Geometry.ArcBoundary

/-! One angle threshold for all four arcs, uniform in both radii.
The assembled patch is an actual cap graph with four supporting circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Set Real
open scoped Topology

def asComplex (p : Plane) : ℂ := Complex.mk p.1 p.2

theorem continuous_asComplex : Continuous asComplex :=
  Complex.equivRealProdCLM.symm.continuous

def supportCircle (p u : Plane) (s : ℝ) : ℂ × ℝ := (asComplex (p - s • u), |s|)

theorem arc_distance {p u v z : Plane} {s : ℝ} (hz : z ∈ arcSection p u v s) :
    dist (asComplex z) (supportCircle p u s).1 = (supportCircle p u s).2 := by
  obtain ⟨t, _, rfl⟩ := hz
  have he : asComplex (arcPath p u v s t) - asComplex (p - s • u) =
      asComplex (s • normal (arcAngle u v t)) := by
    apply Complex.ext <;> simp [asComplex, arcPath, circleArc, arcEnd] <;> ring
  rw [supportCircle, dist_eq_norm, he, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    Complex.sq_norm]
  change square (s • normal (arcAngle u v t)) = s ^ 2
  rw [square_smul, square_normal, mul_one]

namespace FourArc

structure Tiny (a : ℝ) : Prop where
  pos : 0 < a
  small : 16 * a ≤ 1 / 4
  zero : NearTop a (n₀ a)
  first : NearTop a (n₁ a)
  second : NearTop a (n₂ a)
  third : NearTop a (n₃ a)
  last : NearTop a (n₄ a)
  one : 7 * a < angle (n₁ a) - angle (n₀ a)
  two : 8 * a < angle (n₁ a) - angle (n₂ a)
  three : 15 * a < angle (n₃ a) - angle (n₂ a)
  four : 2 * a < angle (n₃ a) - angle (n₄ a)

theorem eventually_tiny : ∀ᶠ a in 𝓝[>] (0 : ℝ), Tiny a := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)), slope₀.near_top (by norm_num),
    slope₁.near_top (by norm_num), slope₂.near_top (by norm_num), slope₃.near_top (by norm_num),
    slope₄.near_top (by norm_num), eventually_turns] with a h ha h₀ h₁ h₂ h₃ h₄ ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  exact ⟨h, by linarith only [show a < 1 / 64 from ha], h₀, h₁, h₂, h₃, h₄, h1, h2, h3, h4⟩

variable {R r a : ℝ} {g : CapGraph}

theorem Tiny.graph (h : Tiny a) (hR : 0 < R) (hr : 0 < r) :
    GraphSpan (chain R r a) (0, R + 2 * r) (p₄ R r a) ∧ UnitSlope (chain R r a) := by
  have ha : 16 * a ≤ 1 / 2 := by linarith [h.small]
  have q₀ := arcSection_graph (p := p₀ R r a) h.zero.chart h.first.chart
    (mul_pos hr (by linarith [h.pos, h.one]))
  have q₁ := arcSection_graph (p := p₁ R r a) h.first.chart h.second.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [h.pos, h.two]))
  have q₂ := arcSection_graph (p := p₂ R r a) h.second.chart h.third.chart
    (mul_pos hr (by linarith [h.pos, h.three]))
  have q₃ := arcSection_graph (p := p₃ R r a) h.third.chart h.last.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [h.pos, h.four]))
  have h₀ := UnitSlope.arc h.zero h.first ha (p₀ R r a) r
  have h₁ := UnitSlope.arc h.first h.second ha (p₁ R r a) (-R)
  have h₂ := UnitSlope.arc h.second h.third ha (p₂ R r a) r
  have h₃ := UnitSlope.arc h.third h.last ha (p₃ R r a) (-R)
  refine ⟨?_, ((h₀.join h₁ q₀ q₁).join h₂ (q₀.join q₁) q₂).join h₃
    ((q₀.join q₁).join q₂) q₃⟩
  have he : p₀ R r a = (0, R + 2 * r) := by ext <;> simp [p₀, n₀]
  rw [← he]
  exact ((q₀.join q₁).join q₂).join q₃

/-- A physical cap at the indicated radii and aperture. -/
structure Patch (g : CapGraph) (R r a : ℝ) : Prop where
  outer : 0 < R
  inner : 0 < r
  tiny : Tiny a
  radius : g.T = R + 2 * r
  endx : g.b = (p₄ R r a).1
  trace : g.Traces (chain R r a)

theorem Tiny.patch (h : Tiny a) (hR : 0 < R) (hr : 0 < r) :
    ∃ g, Patch g R r a := by
  have ht : 0 < R + 2 * r := by linarith
  have hy : 0 < (n₄ a).2 := by
    have hl := (UnitSlope.cap_normal
      (h.last.bound.trans (show 16 * a ≤ 1 / 2 by linarith [h.small]))).2
    rwa [h.last.chart] at hl
  have hx : (n₄ a).1 ≤ 1 / 4 := by
    have hl : |(normal (angle (n₄ a))).1| ≤ 1 / 4 :=
      abs_sin_le_abs.trans (h.last.bound.trans h.small)
    rw [h.last.chart] at hl
    exact (le_abs_self _).trans hl
  obtain ⟨hg, hs⟩ := h.graph hR hr
  obtain ⟨g, ht', hb, he⟩ := hg.cap hs ht
    (by rw [closure, Prod.smul_fst, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left hx ht.le])
    (by rw [closure, Prod.smul_snd, smul_eq_mul]; exact mul_pos ht hy)
    (by rw [closure, square_smul, n₄, square_normal, mul_one])
  exact ⟨g, hR, hr, h, ht', hb, he⟩

def circles (R r a : ℝ) : Set (ℂ × ℝ) :=
  {supportCircle (p₀ R r a) (n₀ a) r, supportCircle (p₁ R r a) (n₁ a) (-R),
    supportCircle (p₂ R r a) (n₂ a) r, supportCircle (p₃ R r a) (n₃ a) (-R)}

theorem Patch.supported (h : Patch g R r a) : g.Supported (circles R r a) := by
  refine ⟨by simp [circles], ?_⟩
  intro x hx
  have hu := (h.tiny.graph h.outer h.inner).1
  have hs : x ∈ Prod.fst '' chain R r a := by rwa [hu.extent, ← h.endx]
  obtain ⟨z, hz, rfl⟩ := hs
  have he : g.edge z.1 = asComplex z := Complex.ext rfl (h.trace _ hz)
  rw [he]
  rcases hz with ((hz | hz) | hz) | hz
  · exact ⟨_, Or.inl rfl, arc_distance hz⟩
  · exact ⟨_, Or.inr (Or.inl rfl), arc_distance hz⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), arc_distance hz⟩
  exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), arc_distance hz⟩

end FourArc
end UniqueCFT.Geometry
end
