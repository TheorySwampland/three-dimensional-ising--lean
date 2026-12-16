module

public import UniqueCFT.Geometry.Wedge.Flow
public import UniqueCFT.Geometry.Wedge.Defect
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Multiplication survives almost-everywhere strong convergence

A single translate of the full-measure set at a time suffices. This
avoids choosing a common invariant set for uncountably many translates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open MeasureTheory Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def StronglyContinuous (F : ℝ → Motion H) : Prop :=
  ∀ x : H, Continuous (fun t => F t x)

theorem StronglyContinuous.mul {F G : ℝ → Motion H}
    (hf : StronglyContinuous F) (hg : StronglyContinuous G) :
    StronglyContinuous (fun t => F t * G t) := by
  intro x
  apply continuous_iff_continuousAt.mpr
  intro s
  have hf' : StrongLimit F (𝓝 s) (F s) := fun y => (hf y).tendsto s
  have hg' : StrongLimit G (𝓝 s) (G s) := fun y => (hg y).tendsto s
  exact hf'.mul hg' x

variable {μ : Measure ℝ} [μ.IsAddLeftInvariant] [μ.IsOpenPosMeasure]
    {F : ℝ → Motion H} {Y : ℕ → Flow (Motion H)}

theorem StronglyContinuous.law (hf : StronglyContinuous F)
    (h : ∀ᵐ t ∂μ, StrongLimit (fun j => Y j t) atTop (F t)) (s t : ℝ) :
    F (s+t) = F s * F t := by
  have ha : ∀ᵐ u ∂μ, ∀ v, F (u+v) = F u * F v := by
    filter_upwards [h] with u hu
    have hh := (measurePreserving_add_left μ u).quasiMeasurePreserving.ae h
    have he : ∀ᵐ v ∂μ, F (u+v) = F u * F v := by
      filter_upwards [h, hh] with v hv huv
      change StrongLimit (fun j => Y j (u+v)) atTop (F (u+v)) at huv
      simp only [Flow.add] at huv
      exact huv.unique (hu.mul hv)
    intro v
    ext x
    have hl : Continuous (fun z => F (u+z) x) :=
      (hf x).comp (continuous_const.add continuous_id)
    have hr : Continuous (fun z => (F u * F z) x) :=
      (F u).continuous.comp (hf x)
    apply congrFun (f := fun z => F (u+z) x) (g := fun z => (F u * F z) x) _ v
    apply (hl.ae_eq_iff_eq μ hr).mp
    filter_upwards [he] with z hz
    rw [hz]
  ext x
  have hl : Continuous (fun u => F (u+t) x) :=
    (hf x).comp (continuous_id.add continuous_const)
  have hr : Continuous (fun u => (F u * F t) x) := hf (F t x)
  apply congrFun (f := fun u => F (u+t) x) (g := fun u => (F u * F t) x) _ s
  apply (hl.ae_eq_iff_eq μ hr).mp
  filter_upwards [ha] with u hu
  rw [hu]

namespace Corner

/-- The conditional information estimates are evaluated on finite
matrices. Y is only required to be a group separately at each index. -/
theorem law {Ω : H} {D E : Set H} {C : ℕ → ℝ → Motion H}
    {A T : ℝ → Motion H} {η : ℕ → ℕ → ℝ → ℝ} {w : ℝ → ℝ≥0∞}
    (hd : Dense D) (he : Dense E) (hc : ∀ t, StrongLimit (fun j => C j t) atTop (A t))
    (ha : StronglyContinuous A) (ht : StronglyContinuous T)
    (hp : ∀ t, Paired Ω D E (fun j => Y j t) (fun j => C j t) (T t)
      (fun j m => η j m t))
    (hw : ∀ᵐ t ∂μ, 0 < w t)
    (hm : ∀ j m, Measurable (fun t => w t * (ENNReal.ofReal (η j m t))^2))
    (hs : (∑' j, liminf (fun m => ∫⁻ t, w t * (ENNReal.ofReal (η j m t))^2 ∂μ)
      atTop) ≠ ∞) (s t : ℝ) :
    A (s+t) * T (s+t) = A s * T s * (A t * T t) := by
  apply (ha.mul ht).law (Y := Y) (μ := μ) _ s t
  filter_upwards [ae_vanishing hw hm hs] with u hu
  exact (hp u).strong hd he (hc u) hu

end Corner
end UniqueCFT.Geometry.Wedge
end
