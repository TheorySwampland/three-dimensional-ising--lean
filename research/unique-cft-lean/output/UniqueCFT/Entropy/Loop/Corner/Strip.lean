module

public import UniqueCFT.Entropy.Inner.Polygon.Root
public import UniqueCFT.Entropy.Loop.TorqueEqual
public import UniqueCFT.Entropy.Strip.Rate

/-! A translated front of a semi-infinite strip. The graph is parameterized
downward from the top edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Filter TwoSided Inner.Polygon
open scoped Topology

variable {S : Finset Site → ℝ} {M H : ℝ} {f : ℝ → ℝ}

def front (H : ℝ) (f : ℝ → ℝ) :=
  {z : ℂ | -z.im ∈ Ioo 0 H ∧ -f (-z.im) < z.re}

def UntiedFront (H : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) H), ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
    let z := Complex.mk (-f y) (-y) + rotation a (embed i)
    (-z.im ∈ Ioo 0 H → z.re ≠ -f (-z.im))

theorem measurable_front (H : ℝ) (hf : Measurable f) : MeasurableSet (front H f) :=
  (Complex.measurable_im.neg measurableSet_Ioo).inter
    (measurableSet_lt (hf.comp Complex.measurable_im.neg).neg Complex.measurable_re)

theorem measurable_front_cost (S : Finset Site → ℝ) (H : ℝ) (hf : Measurable f) :
    Measurable (fun y => rootCost S (front H f) (Complex.mk (-f y) (-y))) := by
  apply measurable_rootCost S (K := fun _ => front H f) (measurable_snd (measurable_front H hf))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hf.neg.prodMk measurable_id'.neg)

theorem integrable_front (hm : SiteBound S M) (H : ℝ) (hf : Measurable f) :
    IntegrableOn (fun y => rootCost S (front H f) (Complex.mk (-f y) (-y))) (Ioo 0 H) :=
  Integrable.of_bound (measurable_front_cost S H hf).aestronglyMeasurable M
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact rootCost_bound hm _ _)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
