module

public import UniqueCFT.Geometry.LoopEndpoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Linear testing of the four-arc and loop identities.
The test measure can include the two physical radii, an angle window and
a time shift. Every operation records integrability at the given mesh.
No uniform bound on the bulk or normal pressure is imposed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Filter FourArc
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A scalar reading and its tested value. Integrability is kept explicit
so a divergent integral cannot pass as a vanishing error. -/
structure Tested (μ : Measure Ω) (f : Ω → ℝ) (v : ℝ) : Prop where
  integrable : Integrable f μ
  value : (∫ p, f p ∂μ) = v

namespace Tested

variable {f g : Ω → ℝ} {u v : ℝ}

theorem add (hf : Tested μ f u) (hg : Tested μ g v) :
    Tested μ (fun p => f p + g p) (u + v) :=
  ⟨hf.integrable.add hg.integrable, by rw [integral_add hf.integrable hg.integrable, hf.value, hg.value]⟩

theorem sub (hf : Tested μ f u) (hg : Tested μ g v) :
    Tested μ (fun p => f p - g p) (u - v) :=
  ⟨hf.integrable.sub hg.integrable, by rw [integral_sub hf.integrable hg.integrable, hf.value, hg.value]⟩

theorem scale (hf : Tested μ f u) (c : ℝ) : Tested μ (fun p => c * f p) (c * u) :=
  ⟨hf.integrable.const_mul c, by rw [integral_const_mul, hf.value]⟩

theorem congr (hf : Tested μ f u) (he : f =ᵐ[μ] g) : Tested μ g u :=
  ⟨hf.integrable.congr he, (integral_congr_ae he).symm.trans hf.value⟩

end Tested

/-- All three components use exactly the same test. -/
structure WingTest (μ : Measure Ω) (w : Ω → WingReading) (s : WingReading) : Prop where
  pos : Tested μ (fun p => (w p).pos) s.pos
  neg : Tested μ (fun p => (w p).neg) s.neg
  pressure : Tested μ (fun p => (w p).pressure) s.pressure

/-- The five reduced junction measurements against the original test. -/
structure RepairTest (μ : Measure Ω) (p : Ω → RepairReading) (m : RepairReading) : Prop where
  lower : Tested μ (fun u => (p u).lower) m.lower
  first : WingTest μ (fun u => (p u).first) m.first
  second : WingTest μ (fun u => (p u).second) m.second
  third : WingTest μ (fun u => (p u).third) m.third
  exit : Tested μ (fun u => (p u).exit) m.exit

/-- The reference loop tested against the same measure as both repair graphs. -/
structure LoopTest (μ : Measure Ω) (p : Ω → LoopReading) (q : LoopReading) : Prop where
  bulk : Tested μ (fun u => (p u).bulk) q.bulk
  upper : Tested μ (fun u => (p u).upper) q.upper
  lower : Tested μ (fun u => (p u).lower) q.lower
  inner : Tested μ (fun u => (p u).inner) q.inner
  outer : Tested μ (fun u => (p u).outer) q.outer
  pressure : Tested μ (fun u => (p u).pressure) q.pressure
  base : Tested μ (fun u => (p u).base) q.base
  transfer : Tested μ (fun u => (p u).transfer) q.transfer

theorem WingTest.turn {w : Ω → WingReading} {s : WingReading}
    (h : WingTest μ w s) (d j v : ℝ) :
    Tested μ (fun p => (w p).turn d j v) (s.turn d j v) :=
  (((h.pos.scale (-j)).add (h.neg.scale (1 + j))).scale d).add (h.pressure.scale v)

variable {m : RepairReading} {w : Ω → RepairReading} {p : Ω → LoopReading} {q : LoopReading}

/-- The exact angular coefficients can be used after testing over radii. -/
theorem RepairTest.torque (h : RepairTest μ w m) (h₀ : LoopTest μ p q) (a : ℝ) :
    Tested μ (fun u => (w u).torque a (p u).bulk) (m.torque a q.bulk) :=
  ((((h.lower.sub h₀.bulk).add (h.first.turn 1 (height₁ a) (lever₁ a))).add
    (h.second.turn (-1) (height₂ a) (lever₂ a))).add
    (h.third.turn 1 (height₃ a) (lever₃ a))).sub h.exit

/-- Transfer the original five-junction torque with radii varying across
the test. No independent averaging of the auxiliary radius is introduced. -/
theorem RepairTest.measured_torque (h : RepairTest μ w m) (h₀ : LoopTest μ p q)
    {a : ℝ} (h₁ : square (n₁ a) = 1) (h₃ : square (n₃ a) = 1)
    (r₁ r₂ X Y Z : Ω → ℝ) (M : Ω → RepairMeasurement)
    (hr : ∀ᵐ u ∂μ, w u = (M u).reduce (r₁ u) (r₂ u) (Y u) (Z u))
    (hb : ∀ᵐ u ∂μ, (p u).bulk = (r₁ u + r₂ u) * Y u) :
    Tested μ (fun u => (M u).torque (r₁ u) (r₂ u) a (X u) (Y u) (Z u)) (m.torque a q.bulk) := by
  apply (h.torque h₀ a).congr
  filter_upwards [hr, hb] with u hu hv
  rw [hu, hv, RepairMeasurement.torque_eq _ _ _ _ _ _ _ h₁ h₃]

theorem LoopTest.balance (h : LoopTest μ p q) :
    Tested μ (fun u => (p u).balance) q.balance :=
  (h.base.sub h.transfer).sub ((((h.bulk.scale 2).sub h.upper).sub h.lower).scale (2 * Real.pi))

theorem LoopTest.top (h : LoopTest μ p q) : Tested μ (fun u => (p u).top) q.top :=
  (h.upper.sub h.bulk).sub h.inner

theorem LoopTest.potential (h : LoopTest μ p q) :
    Tested μ (fun u => (p u).potential) q.potential :=
  h.base.add (h.outer.scale (2 * Real.pi))

end UniqueCFT.Geometry
end
