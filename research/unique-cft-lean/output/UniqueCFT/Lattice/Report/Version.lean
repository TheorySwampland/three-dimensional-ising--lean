module

public import UniqueCFT.Lattice.Report.Screen
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! A continuous law for a single letter given its exterior, defined
on every configuration. Full support makes the law independent of the
exhaustion and the auxiliary reference letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology Classical

variable {I A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [TopologicalSpace A] (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)

/-- Every nonempty open set contains a finite record of positive probability. -/
instance table_full_support : (table K ν).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨s, V, hv, hsub⟩ := isOpen_pi_iff.mp hU a ha
    have hs : record s a ⊆ U := by
      intro x hx
      exact hsub fun i hi => (hx i hi).symm ▸ (hv i hi).2
    exact ((ENNReal.toReal_pos_iff.mp (table_record_pos K ν s a)).1.trans_le
      (measure_mono hs)).ne'

/-- The specification ignores the distinguished input, is continuous
in all other entries and is a version of the conditional law. -/
structure Version (i : I) where
  kernel : (I → A) → Law A
  continuous : ∀ b, Continuous (fun x => (kernel x).mass b)
  exterior : ∀ x y, (∀ j, j ≠ i → x j = y j) → kernel x = kernel y
  agrees : ∀ b, (fun x => (kernel x).mass b) =ᵐ[table K ν]
    (table K ν)[{x : I → A | x i = b}.indicator (fun _ => (1 : ℝ)) |
      cylinderEvents {j | j ≠ i}]

variable {K ν} {i : I}

theorem Version.unique (P Q : Version K ν i) : P.kernel = Q.kernel := by
  funext x
  ext b
  exact congrFun (Measure.eq_of_ae_eq ((P.agrees b).trans (Q.agrees b).symm)
    (P.continuous b) (Q.continuous b)) x

/-- Screening at one reference letter constructs this unique everywhere
defined version by uniform convergence of the finite exterior formulas. -/
theorem Screens.version [DiscreteTopology A] {s : ExteriorBox i} {c : A}
    (h : Screens K ν s c) : ∃ Q : Version K ν i, ∀ b, TendstoUniformly
      (fun n a => (conditioned K ν (s.cells n) a (K i)).mass b)
      (fun a => (Q.kernel a).mass b) atTop := by
  obtain ⟨Q, hQ⟩ := h.continuous_version
  have he (x y : I → A) (hxy : ∀ j, j ≠ i → x j = y j) : Q x = Q y := by
    ext b
    have hh := (hQ b).2.1
    refine tendsto_nhds_unique ((hh.tendsto_at x).congr ?_) (hh.tendsto_at y)
    intro n
    exact reads_conditioned K ν (s.cells n) i b x y fun j hj =>
      hxy j (by rintro rfl; exact s.avoids n hj)
  exact ⟨⟨Q, fun b => (hQ b).1, he, fun b => (hQ b).2.2⟩, fun b => (hQ b).2.1⟩

end UniqueCFT.Report.Instrument
end
