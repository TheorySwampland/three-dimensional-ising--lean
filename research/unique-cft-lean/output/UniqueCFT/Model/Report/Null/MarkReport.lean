module

public import UniqueCFT.Model.Report.Null.MarkExpectation
public import UniqueCFT.Lattice.Report.Lift.TablePair

/-! A pair of posterior marks on the stationary table. At integer
separation the discrepancy from the unobserved field pair is bounded
by the exploration cost at one sixteenth of the Euclidean separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory
open Report Report.Lift Report.Projection

def tableKernel {A : Type} [MeasurableSpace A] (M : Measure (Site → A))
    (F G : (Site → A) → ℝ) (z : Grid) : ℝ :=
  ∫ x, F (Projection.shift (mark z 0) x) * G (Projection.shift (mark z 1) x) ∂M

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) {u v : Space μ} {z : Grid}

def reported (μ : FieldLaw) {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {J : Kernel A} (hL : Local J R) (u v : Space μ) : Grid → ℝ :=
  tableKernel (table μ hL) (posterior μ J u.val) (posterior μ J v.val)

include h

theorem reported_origin (u v : Space μ) (z : Grid) :
    reported μ hL u v z =
      ∫ x, posterior μ K u.val x * posterior μ K (distant hμ z v) x ∂table μ hL := by
  rw [reported,tableKernel,integral_table_shift_pair hμ hL,distant,
    posterior_shift hμ hL (physical_uniform h) bounded_unit (below_inside μ v.property)]
  rfl

theorem reported_defect (hz : 10 ≤ width z) (hA : 0 < A) (hB : 0 < B)
    (hu : Essential u A) (hv : Essential v B) :
    |raw hμ u v z - reported μ hL u v z| ≤
      A*B*(3*Reach.budget (width z/2) (box (2*width z)) (box (2*width z))) := by
  rw [raw_origin,reported_origin hμ h]
  exact posterior_defect h hL hz (below_inside μ u.property) (distant_outside hμ hz v)
    (distant_local hμ z v) (bounded_window _) hA hB hu (distant_bound hμ hv z)

end UniqueCFT.Radial.Mark
end
