module

public import UniqueCFT.Entropy.Inner.Polygon.Slope
public import UniqueCFT.Geometry.Polygon.Graph

/-! Parameter measurability of the two actual averaged arc costs,
including the unbounded left continuation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L R : X → ℝ} {Z : X → ℂ}

theorem measurable_reach_on (V : Set ℝ) (hn : 0 < n) (hl : Continuous L) (hr : Continuous R)
    (hz : Continuous Z) :
    MeasurableSet {x | ∃ s ∈ V, Z x - (s:ℂ) ∈ rounded n (L x) (R x)} := by
  let U := {x | ∃ s ∈ V, ∃ w ∈ core n 1,
    dist (Z x - (s:ℂ)) (L x • w) < R x}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨s,hs,w,hw,h⟩
    exact Filter.mem_of_superset
      ((isOpen_lt ((hz.sub continuous_const).dist (hl.smul continuous_const)) hr).mem_nhds h)
      fun _ hy => ⟨s,hs,w,hw,hy⟩
  have he : {x | ∃ s ∈ V, Z x - (s:ℂ) ∈ rounded n (L x) (R x)} = {x | 0 ≤ L x} ∩ U := by
    ext x
    simp only [U, mem_ofPred_eq, mem_rounded_iff hn, Set.mem_inter_iff]
    constructor
    · rintro ⟨s,hs,hy,h⟩
      exact ⟨hy,s,hs,h⟩
    · rintro ⟨hy,s,hs,h⟩
      exact ⟨s,hs,hy,h⟩
  rw [he]
  exact (measurableSet_le measurable_const hl.measurable).inter hu.measurableSet

theorem measurable_reach (hn : 0 < n) (hl : Continuous L) (hr : Continuous R)
    (hz : Continuous Z) :
    MeasurableSet {x | Z x ∈ leftReach (rounded n (L x) (R x))} :=
  measurable_reach_on (Iic 0) hn hl hr hz

theorem measurable_tube (hl : Continuous L) (hr : Continuous R) :
    MeasurableSet {p : X × ℂ | p.2 ∈ tube (R p.1) (-(L p.1)) 0} := by
  have he := Complex.continuous_re.comp (show Continuous (Prod.snd : X × ℂ → ℂ) from continuous_snd)
  have hi := Complex.continuous_im.comp (show Continuous (Prod.snd : X × ℂ → ℂ) from continuous_snd)
  have hc : Continuous (fun p : X × ℂ => chord (R p.1) p.2.im) :=
    continuous_sqrt.comp (((hr.comp continuous_fst).pow 2).sub (hi.pow 2))
  exact ((isOpen_lt hi.abs (hr.comp continuous_fst)).inter
    ((isOpen_lt ((hl.comp continuous_fst).neg.sub hc) he).inter
      (isOpen_lt he (continuous_const.add hc)))).measurableSet

theorem measurable_edgeCost (S : Finset Site → ℝ) (hn : 0 < n)
    (hl : Continuous L) (hr : Continuous R) (η : ℝ) :
    Measurable (fun x => edgeCost S (R x) (rounded n (L x) (R x)) η) := by
  let f := fun p : X × ℝ => capPoint (R p.1) 0 p.2
  let K := fun p : X × ℝ => rounded n (L p.1) (R p.1)
  have hf : Measurable f :=
    measurable_capPoint ((hr.comp continuous_fst).measurable) measurable_const measurable_snd
  have hk : MeasurableSet {p : (X × ℝ) × ℂ | p.2 ∈ K p.1} :=
    measurable_rounded hn (hl.comp (continuous_fst.comp continuous_fst))
      (hr.comp (continuous_fst.comp continuous_fst)) continuous_snd
  have hu : MeasurableSet {p : (X × ℝ) × ℂ | p.2 ∈ leftReach (K p.1)} :=
    measurable_reach hn (hl.comp (continuous_fst.comp continuous_fst))
      (hr.comp (continuous_fst.comp continuous_fst)) continuous_snd
  have hm : Measurable (fun p : X × ℝ => edgeDensity S (R p.1) (K p) p.2) :=
    (((hr.measurable.comp measurable_fst).pow_const 2).mul
      (continuous_sin.measurable.comp measurable_snd)).mul
        ((measurable_rootCost S hk hf).sub (measurable_rootCost S hu hf))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_seamCost (S : Finset Site → ℝ) (hn : 0 < n)
    (hl : Continuous L) (hr : Continuous R) (η : ℝ) :
    Measurable (fun x => seamCost S (R x) (L x) (rounded n (L x) (R x)) η) := by
  let f := fun p : X × ℝ => capPoint (R p.1) 0 p.2
  let K := fun p : X × ℝ => rounded n (L p.1) (R p.1)
  have hf : Measurable f :=
    measurable_capPoint ((hr.comp continuous_fst).measurable) measurable_const measurable_snd
  have hk : MeasurableSet {p : (X × ℝ) × ℂ | p.2 ∈ K p.1} :=
    measurable_rounded hn (hl.comp (continuous_fst.comp continuous_fst))
      (hr.comp (continuous_fst.comp continuous_fst)) continuous_snd
  have ht := measurable_tube (L := fun p : X × ℝ => L p.1) (R := fun p : X × ℝ => R p.1)
    (hl.comp continuous_fst) (hr.comp continuous_fst)
  have hm : Measurable (fun p : X × ℝ => seamDensity S (R p.1) (L p.1) (K p) p.2) :=
    ((hr.measurable.comp measurable_fst).pow_const 2).mul
      ((measurable_rootCost S ht hf).sub (measurable_rootCost S hk hf))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
