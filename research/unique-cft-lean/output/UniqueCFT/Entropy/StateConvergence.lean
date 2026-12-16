module

public import UniqueCFT.Entropy.StateMixing
public import UniqueCFT.Entropy.PlaneFinite

/-!
# Local convergence of square-root states with varying laws

Convergence on every fixed cylinder gives the upper bound by discarding
remote information. Uniform conditional mixing gives the lower bound by
restoring that information at arbitrarily small multiplicative cost.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Filter Mixing
open scoped Topology

variable {ι I : Type*} {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {U : I → Finset ι} {l : Filter I}

/-- Local weak convergence, stated just on binary cylinders. -/
def CylinderConverges (μ : I → ProbabilityMeasure (ι → Bool)) (l : Filter I)
    (ν : ProbabilityMeasure (ι → Bool)) : Prop :=
  ∀ (s : Finset ι) (x : Pattern s), Tendsto (fun i => (μ i).toMeasure.real (cylinder x))
    l (𝓝 (ν.toMeasure.real (cylinder x)))

variable [DecidableEq ι]

/-- Conditional mixing of a fixed inner region with the entire remote
part of the growing volume, after reading the intervening spins. -/
def ExteriorMixing (μ : I → ProbabilityMeasure (ι → Bool)) (U : I → Finset ι)
    (l : Filter I) : Prop :=
  ∀ (s : Finset ι) (D : ℝ), 1 < D → ∃ t : Finset ι, s ⊆ t ∧
    ∀ᶠ i in l, ∀ z : Pattern (t \ s), CrossRatioBound (pinnedTable (μ i) s (U i \ t) z) (D ^ 4)

variable {s t : Finset ι}

theorem CylinderConverges.inter_cylinder (h : CylinderConverges μ l ν)
    (hd : Disjoint s t) (x : Pattern s) (z : Pattern t) :
    Tendsto (fun i => (μ i).toMeasure.real (cylinder x ∩ cylinder z)) l
      (𝓝 (ν.toMeasure.real (cylinder x ∩ cylinder z))) := by
  rw [← cylinder_split_symm hd rfl]
  exact h _ _

theorem CylinderConverges.reduction_apply (h : CylinderConverges μ l ν)
    (hd : Disjoint s t) (x y : Pattern s) :
    Tendsto (fun i => reduction (μ i) s t x y) l (𝓝 (reduction ν s t x y)) := by
  simp only [Entropy.reduction_apply]
  exact tendsto_finsetSum _ fun z _ =>
    (h.inter_cylinder hd x z).sqrt.mul (h.inter_cylinder hd y z).sqrt

private theorem localState_le (ν : ProbabilityMeasure (ι → Bool))
    (t : Finset ι) (x y : Pattern s) :
    localState ν s x y ≤ reduction ν s (t \ s) x y := by
  apply le_of_tendsto (tendsto_reduction_apply ν x y)
  filter_upwards [eventually_ge_atTop t] with u hu
  exact reduction_antitone ν x y (sdiff_le_sdiff_right hu)

private theorem exists_mul_lt {a b : ℝ} (h : a < b) : ∃ D : ℝ, 1 < D ∧ D * a < b := by
  have ht : Tendsto (fun D : ℝ => D * a) (𝓝[>] 1) (𝓝 (1 * a)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  have hh : ∀ᶠ D : ℝ in 𝓝[>] 1, 1 < D := self_mem_nhdsWithin
  exact (hh.and (ht.eventually_lt_const (by simpa using h))).exists

theorem ExteriorMixing.tendsto_reduction_apply
    (hm : ExteriorMixing μ U l) (hc : CylinderConverges μ l ν)
    (hU : Tendsto U l atTop) (x y : Pattern s) :
    Tendsto (fun i => reduction (μ i) s (U i \ s) x y) l
      (𝓝 (localState ν s x y)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨D, hD, hDa⟩ := exists_mul_lt ha
    have hD₀ := zero_le_one.trans hD.le
    obtain ⟨t, hst, hmix⟩ := hm s D hD
    have hh := hDa.trans_le (localState_le ν t x y)
    have ht := (hc.reduction_apply disjoint_sdiff_self_right x y).eventually_const_lt hh
    filter_upwards [hmix, ht, hU.eventually (eventually_ge_atTop t)] with i hi hi' hti
    have hd : Disjoint (t \ s) (U i \ t) :=
      disjoint_sdiff_self_right.mono_left Finset.sdiff_subset
    have he : t \ s ∪ U i \ t = U i \ s := by
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have h₁ := fun (hj : j ∈ s) => hst hj
      have h₂ := fun (hj : j ∈ t) => hti hj
      tauto
    exact lt_of_mul_lt_mul_left
      (hi'.trans_le (reduction_le_of_pinnedTable (μ i) hd he hD₀ hi x y)) hD₀
  · intro b hb
    obtain ⟨t, ht⟩ := ((Entropy.tendsto_reduction_apply ν x y).eventually_lt_const hb).exists
    have hh := (hc.reduction_apply disjoint_sdiff_self_right x y).eventually_lt_const ht
    filter_upwards [hh, hU.eventually (eventually_ge_atTop t)] with i hi hti
    exact (reduction_antitone (μ i) x y (sdiff_le_sdiff_right hti)).trans_lt hi

/-- The full finite-volume reduced state tends to the canonical local
matrix associated with the limiting law. -/
theorem ExteriorMixing.tendsto_reduction (hm : ExteriorMixing μ U l)
    (hc : CylinderConverges μ l ν) (hU : Tendsto U l atTop) (s : Finset ι) :
    Tendsto (fun i => reduction (μ i) s (U i \ s)) l (𝓝 (localState ν s)) :=
  tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
    hm.tendsto_reduction_apply hc hU x y

theorem ExteriorMixing.tendsto_finiteEntropy (hm : ExteriorMixing μ U l)
    (hc : CylinderConverges μ l ν) (hU : Tendsto U l atTop) (s : Finset ι) :
    Tendsto (fun i => finiteEntropy (μ i) (U i) s) l (𝓝 (regionEntropy ν s)) :=
  tendsto_entropy (hm.tendsto_reduction hc hU s)
    (Eventually.of_forall fun _ => (reduction_posSemidef _ _ _).isHermitian)
    (localState_posSemidef ν s).isHermitian

end UniqueCFT.Entropy
end
