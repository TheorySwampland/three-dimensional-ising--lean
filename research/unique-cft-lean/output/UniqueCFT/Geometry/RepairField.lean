module

public import UniqueCFT.Geometry.RepairRemainder
public import UniqueCFT.Geometry.ArcChain

/-! A common bounded pressure field for the ten contact profiles and
the four interior corrections. The field is measured in area units.
The straight-boundary term is subtracted only in the bulk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory Set Filter FourArc
open scoped Topology

structure RepairField where
  value : Plane → ℝ
  measurable : Measurable value
  bounded : ∃ M : ℝ, ∀ z, |value z| ≤ M
  disk : ℝ → ℝ
  straight : ℝ

namespace RepairField

variable (F : RepairField)

def bulk (r : ℝ) : ℝ := r * F.disk r - F.straight

/-- The pressure deficit on an oriented arc. A negative signed radius
switches the orientation of the compared disk pressure. -/
def deficit (s : ℝ) (z : Plane) : ℝ := |s| * F.disk |s| - s * F.value z

theorem integrable_value {f : ℝ → Plane} (hf : Continuous f) (u v : ℝ) :
    IntervalIntegrable (fun t => F.value (f t)) volume u v := by
  obtain ⟨M, hM⟩ := F.bounded
  exact (intervalIntegrable_const (c := M)).mono_fun'
    (F.measurable.comp hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM (f x))

theorem integrable_deficit {f : ℝ → Plane} (hf : Continuous f) (s u v : ℝ) :
    IntervalIntegrable (fun t => F.deficit s (f t)) volume u v :=
  intervalIntegrable_const.sub ((F.integrable_value hf u v).const_mul s)

def position (p : Plane) (θ s δ φ : ℝ) : Plane :=
  circleArc p (normal θ) s (θ + δ * Real.sign s * φ)

theorem continuous_position (p : Plane) (θ s δ : ℝ) :
    Continuous (position p θ s δ) := by
  unfold position circleArc arcEnd normal
  fun_prop

/-- The contact parameter φ is always positive, on either side. -/
def wing (p : Plane) (θ s δ β : ℝ) : AngularPressure where
  measure := volume.restrict (Ioc 0 (β / 2))
  density φ := F.deficit s (position p θ s δ φ)
  sine_integrable := ((F.integrable_deficit (continuous_position p θ s δ) s 0
    (β / 2)).continuousOn_mul continuous_sin.continuousOn).1
  cosine_integrable := ((F.integrable_deficit (continuous_position p θ s δ) s 0
    (β / 2)).continuousOn_mul continuous_cos.continuousOn).1

def joint (p u : Plane) (s t β : ℝ) : JointPressure :=
  ⟨F.wing p (angle u) s (-1) β, F.wing p (angle u) t 1 β⟩

def pressure (R r a β : ℝ) : RepairPressure :=
  ⟨F.joint (p₀ R r a) (n₀ a) (R + 2 * r) r β,
   F.joint (p₁ R r a) (n₁ a) r (-R) β,
   F.joint (p₂ R r a) (n₂ a) (-R) r β,
   F.joint (p₃ R r a) (n₃ a) r (-R) β,
   F.joint (p₄ R r a) (n₄ a) (-R) (R + 2 * r) β⟩

/-- The fraction of the arc occupied by a contact window. -/
def fraction (u v : Plane) (s β : ℝ) : ℝ :=
  Real.sign s * (β / 2) / (angle v - angle u)

/-- Density is zero on both excluded contact windows. -/
def middle (p u v : Plane) (s β : ℝ) : ArcPressure where
  density := (Ioc (fraction u v s β) (1 - fraction u v s β)).indicator
    (fun t => -(angle v - angle u) * F.deficit s (arcPath p u v s t))
  integrable := by
    have hc : Continuous (arcPath p u v s) :=
      continuous_iff_continuousAt.mpr fun t => (arcPath_deriv p u v s t).continuousAt
    have hi := ((F.integrable_deficit hc s 0 1).const_mul (-(angle v - angle u)))
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi).indicator
      measurableSet_Ioc

def remainder (R r a β : ℝ) : RepairRemainder :=
  ⟨F.middle (p₀ R r a) (n₀ a) (n₁ a) r β,
   F.middle (p₁ R r a) (n₁ a) (n₂ a) (-R) β,
   F.middle (p₂ R r a) (n₂ a) (n₃ a) r β,
   F.middle (p₃ R r a) (n₃ a) (n₄ a) (-R) β⟩

/-- A repair sample constructed from one pressure field. -/
def sample {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (a β : ℝ) : RepairSample :=
  ⟨R, r, hR, hr, F.bulk r, F.bulk R, F.pressure R r a β, F.remainder R r a β⟩

end RepairField
end UniqueCFT.Geometry
end
