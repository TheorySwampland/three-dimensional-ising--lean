module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Linarith

/-! A circular disk modified on a short interval across the top.
Only the graph near the modification and the radius of the original
disk enter the quantitative estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Metric Set Filter MeasureTheory
open scoped Topology

/-- Upper edge of a disk centered at the origin. -/
def diskHeight (T x : ℝ) : ℝ := √(T ^ 2 - x ^ 2)

/-- A graph modification from horizontal coordinate 0 to b, contained
in the middle half of the upper semicircle. Outside this interval the
visible graph is exactly the original circle. -/
structure CapGraph where
  T : ℝ
  b : ℝ
  height : ℝ → ℝ
  pos : 0 < T
  width : 0 < b
  short : b ≤ T / 4
  lip : LipschitzWith 1 height
  start : height 0 = T
  rest : ∀ x, |x| ≤ T / 2 → (x ≤ 0 ∨ b ≤ x) → height x = diskHeight T x

namespace CapGraph

/-- The part of the plane where the top graph can be used. -/
def strip (g : CapGraph) : Set ℂ := {z | |z.re| < g.T / 2 ∧ 0 < z.im}

open Classical in
/-- Take the actual upper graph on the strip and use the disk elsewhere. -/
def body (g : CapGraph) : Set ℂ :=
  {z | if z ∈ g.strip then z.im < g.height z.re else ‖z‖ < g.T}

variable (g : CapGraph) {z : ℂ}

theorem change (x y : ℝ) : |g.height x - g.height y| ≤ |x - y| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using g.lip.dist_le_mul x y

theorem top (x : ℝ) : |g.height x - g.T| ≤ |x| := by
  simpa only [g.start, sub_zero] using g.change x 0

theorem height_range {x : ℝ} (hx : |x| ≤ g.T / 2) :
    g.T / 2 ≤ g.height x ∧ g.height x ≤ 3 * g.T / 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((g.top x).trans hx)
  constructor <;> linarith only [h₁, h₂]

theorem on_strip (hz : z ∈ g.strip) : z ∈ g.body ↔ z.im < g.height z.re := by
  simp only [body, mem_ofPred_eq, ite_eq_left hz]

theorem off_strip (hz : z ∉ g.strip) : z ∈ g.body ↔ ‖z‖ < g.T := by
  simp only [body, mem_ofPred_eq, ite_eq_right hz]

theorem disk_iff (hz : z ∈ g.strip) : ‖z‖ < g.T ↔ z.im < diskHeight g.T z.re := by
  rw [← sq_lt_sq₀ (norm_nonneg _) g.pos.le, Complex.sq_norm, Complex.normSq_apply,
    diskHeight, lt_sqrt hz.2.le]
  constructor <;> intro h <;> linarith only [h]

theorem outside (hx : z.re ≤ 0 ∨ g.b ≤ z.re) : z ∈ g.body ↔ ‖z‖ < g.T := by
  by_cases hz : z ∈ g.strip
  · rw [g.on_strip hz, g.rest _ hz.1.le hx, g.disk_iff hz]
  exact g.off_strip hz

theorem low (hy : z.im < g.T / 2) : z ∈ g.body ↔ ‖z‖ < g.T := by
  by_cases hz : z ∈ g.strip
  · rw [g.on_strip hz]
    have h₁ := hz.1
    have h₂ := hz.2
    refine iff_of_true (hy.trans_le (g.height_range h₁.le).1) ?_
    rw [← sq_lt_sq₀ (norm_nonneg _) g.pos.le, Complex.sq_norm, Complex.normSq_apply]
    have hs := sq_lt_sq' (abs_lt.mp h₁).1 (abs_lt.mp h₁).2
    linarith only [hs, sq_lt_sq' (by linarith : -(g.T / 2) < z.im) hy, sq_pos_of_pos g.pos]
  exact g.off_strip hz

theorem bounded (hz : z ∈ g.body) : ‖z‖ ≤ 2 * g.T := by
  by_cases h : z ∈ g.strip
  · have hu := (g.on_strip h).mp hz
    have he := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h.2] at he
    linarith only [he, h.1, hu, (g.height_range h.1.le).2]
  linarith only [(g.off_strip h).mp hz, g.pos]

theorem open_strip : IsOpen g.strip :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem measurable_body : MeasurableSet g.body := by
  have he : g.body =
      (g.strip ∩ {z | z.im < g.height z.re}) ∪ (g.stripᶜ ∩ {z | ‖z‖ < g.T}) := by
    ext z
    by_cases hz : z ∈ g.strip
    · simp [hz, g.on_strip hz]
    · simp [hz, g.off_strip hz]
  rw [he]
  exact (g.open_strip.measurableSet.inter
    (isOpen_lt Complex.continuous_im (g.lip.continuous.comp Complex.continuous_re)).measurableSet).union
      (g.open_strip.measurableSet.compl.inter (isOpen_lt continuous_norm continuous_const).measurableSet)

end CapGraph
end UniqueCFT.Geometry
end
