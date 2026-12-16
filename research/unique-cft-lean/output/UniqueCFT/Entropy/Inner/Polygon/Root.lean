module

public import UniqueCFT.Entropy.Inner.Profile
public import UniqueCFT.Entropy.Loop.ForceFinite

/-! The one-sided conditioning entropy at a prescribed point. This is
the decreasing limit over finite observations with the root removed.
It agrees with the original finite increment on a bounded open set
when the root lies on the boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

/-- Orientation-averaged increment of the actual root in A. -/
def rootCost (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) :=
  ∫ a, lower S (condition A z a) ∂orientation

variable {S : Finset Site → ℝ} {M r l : ℝ} {A B : Set ℂ} {z : ℂ}

theorem measurable_rootCost {X : Type*} [MeasurableSpace X] (S : Finset Site → ℝ)
    {K : X → Set ℂ} (h : MeasurableSet {p : X × ℂ | p.2 ∈ K p.1})
    {f : X → ℂ} (hf : Measurable f) : Measurable (fun x => rootCost S (K x) (f x)) := by
  have hm : Measurable (fun p : X × Circle => lower S (condition (K p.1) (f p.1) p.2)) := by
    apply measurable_lower
    intro i
    have hu : Measurable (fun p : X × Circle => (p.1, f p.1 + rotation p.2 (embed i))) :=
      measurable_fst.prodMk ((hf.comp measurable_fst).add
        ((Circle.measurable_coe.comp measurable_snd).mul_const _))
    exact hu h
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem rootCost_bound (hb : SiteBound S M) (A : Set ℂ) (z : ℂ) :
    |rootCost S A z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => lower S (condition A z a)) (integrable_const M)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact lower_bound hb _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem integrable_lower (hb : SiteBound S M) (ha : MeasurableSet A) (z : ℂ) :
    Integrable (fun a => lower S (condition A z a)) orientation := by
  have hm : Measurable (fun a => lower S (condition A z a)) := by
    apply measurable_lower
    intro i
    have hu : Measurable (fun a : Circle => z + rotation a (embed i)) :=
      measurable_const.add (Circle.measurable_coe.mul_const _)
    exact hu ha
  exact Integrable.of_bound hm.aestronglyMeasurable M (.of_forall fun _ => by
    rw [Real.norm_eq_abs]
    exact lower_bound hb _)

theorem rootCost_antitone (h : Submodular S) (hb : SiteBound S M)
    (ha : MeasurableSet A) (hb' : MeasurableSet B) (hs : A ⊆ B) (z : ℂ) :
    rootCost S B z ≤ rootCost S A z :=
  integral_mono (integrable_lower hb hb' z) (integrable_lower hb ha z)
    fun _ => lower_antitone h hb (fun _ hi => hs hi)

/-- Every bounded window uses the same environment as the finite
pressure implementation. -/
theorem rootCost_eq_pressure (h : Submodular S) (hb : SiteBound S M)
    (ha : Window A) (z : ℂ) : rootCost S A z = Repair.pressure S A z :=
  integral_congr_ae (.of_forall fun a =>
    Represents.finite (A := condition A z a) (K := Repair.environment A a z)
      (fun i => Repair.mem_env ha a z i) h hb)

theorem rootCost_eq_twoSided (h : Submodular S) (hb : SiteBound S M)
    (he : ExteriorDecay S) (ha : Window A) (z : ℂ) : rootCost S A z = pressure S A z :=
  (rootCost_eq_pressure h hb ha z).trans (finite_pressure h hb he ha z).symm

theorem rootCost_finite (h : Submodular S) (hb : SiteBound S M)
    (ha : Window A) (hz : z ∉ A) :
    rootCost S A z = ∫ a, increment S 0 (sites (rootSample a z) A) ∂orientation := by
  rw [rootCost_eq_pressure h hb ha z]
  refine integral_congr_ae (.of_forall fun a => ?_)
  change increment S 0 ((sites (rootSample a z) A).erase 0) = _
  rw [Finset.erase_eq_of_notMem (root_notMem ha hz a)]

theorem rootCost_tube (h : Submodular S) (hb : SiteBound S M)
    (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (v : ℝ) :
    rootCost S (tube r (-(v*r)) 0) (capPoint r 0 θ) =
      frontDensity S r (capPoint r (v*r) θ) := by
  have hz : capPoint r 0 θ ∉ tube r (-(v*r)) 0 := by
    intro hz
    have he := capTime_capPoint hr.le 0 (Ioo_subset_Icc_self hθ)
    unfold capTime at he
    linarith only [hz.2.2, he]
  rw [rootCost_finite h hb (window_tube _ _ _) hz, frontDensity_capPoint S hr v hθ]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
