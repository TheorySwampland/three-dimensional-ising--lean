module

public import UniqueCFT.Geometry.ArcLoad

/-! Sum the four signed arc integrals and record the exact change of
units between scaled lattice lengths and the unscaled repair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Set Real MeasureTheory

theorem scale_end (p u v : Plane) (s N : ℝ) :
    arcEnd (N • p) u v (N * s) = N • arcEnd p u v s := by
  rw [arcEnd, arcEnd, smul_add, smul_smul]

theorem scale_load (F : Plane → ℝ) (p u v : Plane) (s N : ℝ) :
    arcLoad F (N • p) u v (N * s) = arcLoad (fun z => N ^ 2 * F (N • z)) p u v s := by
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circleArc, scale_end, arm_smul]
  ring

namespace FourArc

variable {g : CapGraph} {R r a : ℝ}

theorem Patch.first (h : Patch g R r a) :
    ArcTrace g (p₀ R r a) (n₀ a) (n₁ a) r :=
  ⟨h.tiny.zero.chart, h.tiny.first.chart, mul_pos h.inner (by linarith [h.tiny.one, h.tiny.pos]),
    fun _ hz => h.trace _ (Or.inl (Or.inl (Or.inl hz)))⟩

theorem Patch.second (h : Patch g R r a) :
    ArcTrace g (p₁ R r a) (n₁ a) (n₂ a) (-R) :=
  ⟨h.tiny.first.chart, h.tiny.second.chart,
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.outer) (by linarith [h.tiny.two, h.tiny.pos]),
    fun _ hz => h.trace _ (Or.inl (Or.inl (Or.inr hz)))⟩

theorem Patch.third (h : Patch g R r a) :
    ArcTrace g (p₂ R r a) (n₂ a) (n₃ a) r :=
  ⟨h.tiny.second.chart, h.tiny.third.chart,
    mul_pos h.inner (by linarith [h.tiny.three, h.tiny.pos]),
    fun _ hz => h.trace _ (Or.inl (Or.inr hz))⟩

theorem Patch.fourth (h : Patch g R r a) :
    ArcTrace g (p₃ R r a) (n₃ a) (n₄ a) (-R) :=
  ⟨h.tiny.third.chart, h.tiny.last.chart,
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr h.outer) (by linarith [h.tiny.four, h.tiny.pos]),
    fun _ hz => h.trace _ (Or.inr hz)⟩

def chainLoad (F : Plane → ℝ) (R r a : ℝ) : ℝ :=
  arcLoad F (p₀ R r a) (n₀ a) (n₁ a) r +
  arcLoad F (p₁ R r a) (n₁ a) (n₂ a) (-R) +
  arcLoad F (p₂ R r a) (n₂ a) (n₃ a) r +
  arcLoad F (p₃ R r a) (n₃ a) (n₄ a) (-R)

theorem Patch.integral (h : Patch g R r a) (F : Plane → ℝ)
    (hi : ∀ u v, IntervalIntegrable (fun x => g.speed x * F (x, g.height x)) volume u v) :
    chainLoad F R r a = ∫ x in (0 : ℝ)..g.b, g.speed x * F (x, g.height x) := by
  rw [chainLoad, ← h.first.integral, ← h.second.integral, ← h.third.integral,
    ← h.fourth.integral]
  unfold p₃ p₂ p₁
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    show (p₀ R r a).1 = 0 by simp [p₀, n₀], h.endx]
  rfl

theorem scale_chain (F : Plane → ℝ) (N R r a : ℝ) :
    chainLoad F (N * R) (N * r) a = chainLoad (fun z => N ^ 2 * F (N • z)) R r a := by
  have h₀ : p₀ (N * R) (N * r) a = N • p₀ R r a := by
    rw [p₀, p₀, smul_smul, mul_add, mul_left_comm N 2]
  simp only [chainLoad, p₃, p₂, p₁, h₀, ← mul_neg, scale_end, scale_load]

end FourArc
end UniqueCFT.Geometry
end
