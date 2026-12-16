module

public import UniqueCFT.Geometry.LoopIncrement
public import UniqueCFT.Geometry.ArcCapPressure

/-! The finite loop balance from disk purity, the single moving cap
derivative and an exact cap partition at a variable cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Real Set
open scoped Interval

/-- Rotating loop before choosing the angular cutoff. -/
structure LoopSweep (X : Type*) where
  entropy : LoopEntropy X
  N : ℝ
  R : ℝ
  r : ℝ
  τ : ℝ
  h : ℝ
  pressure : ℝ → CapPressure
  regular : entropy.Regular
  derivative : ∀ᵐ ψ ∂volume.restrict (uIoc (3 * angleWidth) (4 * angleWidth)),
    deriv entropy.F ψ = (pressure ψ).speed N R r

namespace LoopSweep

variable {X : Type*}

def cap (s : LoopSweep X) (ψ : ℝ) : Cap := (s.pressure ψ).relative s.N s.r s.h

def bulk (s : LoopSweep X) : ℝ := s.N * (s.N * s.r * s.h - s.τ)

def cost (s : LoopSweep X) (x : ℝ) : ℝ := 2 * π * s.τ * s.N * x

/-- The pressure term P restricted to a fixed interior cap. -/
def interior (s : LoopSweep X) (β : ℝ) : ℝ :=
  16 * ∫ ψ in (3 * angleWidth)..(4 * angleWidth), (s.R + s.r) * (s.cap ψ).interior β

/-- Minimal angular integrability for splitting the three contributions. -/
structure Admissible (s : LoopSweep X) (β : ℝ) : Prop where
  lower_bound : 0 ≤ β
  upper_bound : β ≤ π
  upper : IntervalIntegrable (fun ψ => (s.cap ψ).upper β) volume (3 * angleWidth) (4 * angleWidth)
  lower : IntervalIntegrable (fun ψ => (s.cap ψ).lower β) volume (3 * angleWidth) (4 * angleWidth)
  middle : IntervalIntegrable (fun ψ => (s.cap ψ).interior β)
    volume (3 * angleWidth) (4 * angleWidth)

/-- The force and normal references are supplied independently and do
not enter the balance of the original loop. -/
def read (s : LoopSweep X) {β : ℝ} (b : s.Admissible β) (I J H : ℝ) : LoopMeasurement where
  R := s.R
  r := s.r
  bulk := s.bulk
  upper ψ := (s.cap ψ).upper β
  lower ψ := (s.cap ψ).lower β
  int_upper := b.upper
  int_lower := b.lower
  inner := I
  outer := J
  pressure := H
  bR := s.entropy.S s.entropy.inside - s.cost s.R
  bx := s.entropy.S s.entropy.outsideᶜ - s.cost (s.R + 2 * s.r)
  J := s.entropy.observable
  P := s.interior β

theorem step (s : LoopSweep X) :
    (∫ ψ in (3 * angleWidth)..(4 * angleWidth), deriv s.entropy.F ψ -
      (s.cost s.R + s.cost (s.R + 2 * s.r)) / (2 * π)) =
    ∫ ψ in (3 * angleWidth)..(4 * angleWidth),
      (s.R + s.r) * (2 * s.bulk - (s.cap ψ).total) := by
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [s.derivative] with ψ h
  rw [h]
  exact (s.pressure ψ).speed_sub _ _ _ _ _

theorem partition (s : LoopSweep X) {β : ℝ} (b : s.Admissible β) :
    16 * (∫ ψ in (3 * angleWidth)..(4 * angleWidth),
      (s.R + s.r) * (2 * s.bulk - (s.cap ψ).total)) =
      4 * π * (s.R + s.r) * s.bulk - s.interior β -
      16 * ∫ ψ in (3 * angleWidth)..(4 * angleWidth),
        (s.R + s.r) * ((s.cap ψ).upper β + (s.cap ψ).lower β) := by
  have h := b.upper.add b.lower
  have hm := b.middle.add h
  simp_rw [fun ψ => (s.cap ψ).split b.lower_bound b.upper_bound]
  rw [interior, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hm,
    intervalIntegral.integral_add b.middle h, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold angleWidth
  ring

/-- Equation (94), at fixed mesh and cutoff. -/
theorem balanced (s : LoopSweep X) {β : ℝ} (b : s.Admissible β) (I J H : ℝ) :
    (s.read b I J H).Balanced := by
  simp only [LoopMeasurement.Balanced, read]
  rw [s.entropy.increment s.regular, s.step, s.partition b]
  ring

end LoopSweep
end UniqueCFT.Geometry
end
