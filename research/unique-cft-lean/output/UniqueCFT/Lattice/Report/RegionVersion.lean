module

public import UniqueCFT.Lattice.Report.RegionCylinder

/-! The reconstructed block kernels are genuine continuous conditional
probabilities for the whole exterior. Only single-site continuity and
strictly positive table weights enter this extension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open scoped Classical Topology

variable {I A : Type} {s : Finset I}

namespace Outside

variable (E : Outside s)

def filtration (A : Type) [MeasurableSpace A] : Filtration ℕ
    (MeasurableSpace.pi (X := fun _ : I => A)) where
  seq n := cylinderEvents (E.cells n : Set I)
  mono' _ _ h := cylinderEvents_mono (E.mono h)
  le' _ := cylinderEvents_le_pi

theorem sup_filtration (A : Type) [MeasurableSpace A] :
    (⨆ n, E.filtration A n) = cylinderEvents {j | j ∉ s} := by
  apply le_antisymm
  · exact iSup_le fun n => cylinderEvents_mono fun _ hj =>
      Finset.disjoint_left.mp (E.avoids n) hj
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨n, hn⟩ := E.covers j hj
    refine le_iSup_of_le n ?_
    exact (measurable_cylinderEvent_apply (X := fun _ : I => A)
      (Δ := (E.cells n : Set I)) (i := j) hn).comap_le

end Outside

namespace Instrument

variable [DecidableEq I] [Fintype A] {K : I → Instrument A}
    {ν : ProbabilityMeasure SpinConfiguration} {Q : I → (I → A) → Law A}

theorem KernelLimit.agrees [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (h : KernelLimit K ν Q) (E : Outside s) (anchor y : ↥s → A) :
    (fun x => (region Q s x anchor).mass y) =ᵐ[table K ν]
      (table K ν)[(atom s y).indicator (fun _ => (1 : ℝ)) | cylinderEvents {j | j ∉ s}] := by
  have he := ae_all_iff.mpr fun n => block_eq_condExp K ν (E.avoids n) y
  have ht := tendsto_ae_condExp (μ := table K ν) (ℱ := E.filtration A)
    ((atom s y).indicator (fun _ => (1 : ℝ)))
  rw [E.sup_filtration] at ht
  filter_upwards [he, ht] with x hx hlim
  exact tendsto_nhds_unique (h.block E x anchor y) (hlim.congr fun n => (hx n).symm)

theorem region_exterior (Q : I → (I → A) → Law A) (anchor : ↥s → A) {x y : I → A}
    (h : ∀ j, j ∉ s → x j = y j) : region Q s x anchor = region Q s y anchor := by
  have he : entry Q s x = entry Q s y := by
    funext z
    have hw : overwrite s x z.2.1 = overwrite s y z.2.1 := by
      funext j
      by_cases hj : j ∈ s
      · simp [overwrite, hj]
      · simp [overwrite, hj, h j hj]
    rw [entry, entry, hw]
  ext b
  exact congrArg (fun u => Brook.mass u anchor b) he

theorem region_continuous [TopologicalSpace A] (h : ∀ i b, Continuous
    (fun x => (Q i x).mass b)) (s : Finset I) (anchor y : ↥s → A) :
    Continuous (fun x => (region Q s x anchor).mass y) := by
  have hc : Continuous (entry Q s) := by
    apply continuous_pi
    rintro ⟨i,w,b⟩
    refine (h i.val b).comp ?_
    apply continuous_pi
    intro j
    by_cases hj : j ∈ s
    · simp only [overwrite, dite_eq_left hj]
      exact continuous_const
    · simp only [overwrite, dite_eq_right hj]
      exact continuous_apply j
  exact continuous_iff_continuousAt.mpr fun x =>
    ((entry_positive Q s x).mass_analytic anchor y).continuousAt.comp hc.continuousAt

theorem KernelLimit.continuous {K : Site → Instrument A} {ν : CriticalState}
    {Q : Site → (Site → A) → Law A} (h : KernelLimit K ν.val Q)
    (hs : FullSpecification K ν) :
    let _ : TopologicalSpace A := ⊥
    ∀ i b, Continuous (fun x => (Q i x).mass b) := by
  let _ : MeasurableSpace A := ⊤
  let _ : TopologicalSpace A := ⊥
  intro _ i b
  obtain ⟨P, hp, _⟩ := hs i
  have he : (fun x => (Q i x).mass b) = (fun x => (P.kernel x).mass b) :=
    funext fun x => tendsto_nhds_unique (h i (ExteriorBox.cube i) x b)
      ((hp (ExteriorBox.cube i) b).tendsto_at x)
  rw [he]
  exact P.continuous b

end Instrument
end UniqueCFT.Report
end
