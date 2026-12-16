module

public import UniqueCFT.Lattice.Report.Cylinder
public import Mathlib.Probability.Martingale.Convergence

/-! Conditioning on the entire exterior. The finite formulas are versions
of the actual conditional expectations. Along any increasing exhaustion
they converge almost surely without a screening assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology Classical

variable {I A : Type*} [MeasurableSpace A]

theorem cylinderEvents_finset (A : Type*) [MeasurableSpace A] (s : Finset I) :
    cylinderEvents (X := fun _ : I => A) (s : Set I) =
      MeasurableSpace.comap s.restrict MeasurableSpace.pi := by
  have hr : Measurable[cylinderEvents (X := fun _ : I => A) (s : Set I)]
      (s.restrict (π := fun _ => A)) := by
    rw [@measurable_pi_iff]
    exact fun i => measurable_cylinderEvent_apply i.property
  refine le_antisymm ?_ hr.comap_le
  have hc : Measurable[MeasurableSpace.comap s.restrict MeasurableSpace.pi]
      (s.restrict (π := fun _ => A)) := measurable_iff_comap_le.mpr le_rfl
  exact iSup₂_le fun i hi => ((measurable_pi_apply (X := fun _ : ↥s => A) ⟨i, hi⟩).comp hc).comap_le

/-- Increasing finite portions of the complement of a distinguished site. -/
structure ExteriorBox (i : I) where
  cells : ℕ → Finset I
  mono : Monotone cells
  avoids : ∀ n, i ∉ cells n
  covers : ∀ j, j ≠ i → ∃ n, j ∈ cells n

namespace ExteriorBox

variable {i : I} (s : ExteriorBox i)

def filtration (A : Type*) [MeasurableSpace A] :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : I => A)) where
  seq n := cylinderEvents (s.cells n : Set I)
  mono' _ _ h := cylinderEvents_mono (s.mono h)
  le' _ := cylinderEvents_le_pi

theorem sup_filtration (A : Type*) [MeasurableSpace A] :
    (⨆ n, s.filtration A n) = cylinderEvents {j | j ≠ i} := by
  apply le_antisymm
  · exact iSup_le fun n => cylinderEvents_mono fun j hj hji => s.avoids n (hji ▸ hj)
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨n, hn⟩ := s.covers j hj
    refine le_iSup_of_le n ?_
    exact (measurable_cylinderEvent_apply (X := fun _ : I => A)
      (Δ := (s.cells n : Set I)) (i := j) hn).comap_le

end ExteriorBox

namespace Instrument

variable [Fintype A] [MeasurableSingletonClass A]
  (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration) {i : I} (b : A)

/-- The normalized hidden-spin average is a version of the conditional
probability on the indicated exterior record. -/
theorem conditioned_eq_condExp {t : Finset I} (hi : i ∉ t) :
    (fun x => (conditioned K ν t x (K i)).mass b) =ᵐ[table K ν]
      (table K ν)[{x : I → A | x i = b}.indicator (fun _ => (1 : ℝ)) |
        cylinderEvents (t : Set I)] := by
  have := ((K i).kernel (fun _ => false)).nonempty
  have hmeas : Measurable[cylinderEvents (X := fun _ : I => A) (t : Set I)]
      (fun x => (conditioned K ν t x (K i)).mass b) := by
    obtain ⟨g, hg⟩ := (reads_conditioned K ν t i b).factor
    rw [hg, cylinderEvents_finset]
    exact (measurable_of_finite g).comp (measurable_iff_comap_le.mpr le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
    ((integrable_const _).indicator (measurable_letter i b))
    (fun _ _ _ => (conditioned_integrable K ν b t i).integrableOn) ?_
    hmeas.stronglyMeasurable.aestronglyMeasurable
  intro E hE _
  rw [cylinderEvents_finset] at hE
  obtain ⟨D, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  apply conditioned_integral K ν b hi
  intro x y hxy hx
  have he : t.restrict x = t.restrict y := funext fun j => hxy j.val j.property
  exact (show t.restrict y ∈ D from he ▸ (show t.restrict x ∈ D from hx))

/-- Almost-sure convergence to the conditional probability given every
letter except the target. This uses only strict positivity and locality
of the finite reports. -/
theorem conditioned_tendsto_ae (s : ExteriorBox i) :
    ∀ᵐ x ∂table K ν, Tendsto (fun n => (conditioned K ν (s.cells n) x (K i)).mass b)
      atTop (𝓝 (((table K ν)[{x : I → A | x i = b}.indicator (fun _ => (1 : ℝ)) |
        cylinderEvents {j | j ≠ i}]) x)) := by
  have he := ae_all_iff.mpr (fun n => conditioned_eq_condExp K ν b (s.avoids n))
  have ht := tendsto_ae_condExp (μ := table K ν) (ℱ := s.filtration A)
    ({x : I → A | x i = b}.indicator (fun _ => (1 : ℝ)))
  rw [s.sup_filtration] at ht
  filter_upwards [he, ht] with x hx hlim
  exact hlim.congr fun n => (hx n).symm

end Instrument
end UniqueCFT.Report
end
