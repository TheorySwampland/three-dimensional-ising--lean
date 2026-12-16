module

public import UniqueCFT.Lattice.Strip.Window.FieldRatio
public import UniqueCFT.Lattice.Strip.Window.Observable
public import UniqueCFT.Lattice.Strip.Window.OddsComposite

/-! The full scale sequence of the conditional densities on one
physical field realization. The limiting density is a function of
the plane germ, including for an unbounded far record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D Coupling Narrow

namespace Likelihood

variable {a : ℕ → ℝ} {l : ℝ} {S E F : ℕ → Finset PlaneSite} {ω : ℕ → Circle × ℂ}
    {U : Set ℂ} {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {r : UniqueCFT.Transfer.Realization ν p a μ}

theorem RadialCuts.visible (h : RadialCuts a ω S E F (Traced r)) :
    VisibleRatio (planeLaw ν) (law μ) planeMeas (sample r) S E F := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  apply visible_ratio planeMeas_le (positive_planeLaw ν) (sample_law r)
    (zero_lt_one.trans_le hC) hb
  obtain ⟨D, γ, u, v, hD, hγ, hcuts⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hd, he⟩ := strip_control ν hD hγ r.limit.1.2 (.of_forall r.limit.1.1) hε
  obtain ⟨L, R, B, ⟨g⟩, hu, hl, hr, hv, ht⟩ := hcuts δ hδ hd
  refine ⟨fun n => L n ∪ R n, B, observable_four g hu hl hr hv, ?_⟩
  filter_upwards [ht, he] with n hn hx
  exact ⟨hn.1, hx (ω n) (B n) (S n) hn.2.1 hn.2.2⟩

namespace PieceTests

variable (hU : Bornology.IsBounded U) (hl : 0 < l)
    (h : PieceTests a l (Narrow.Germ.cells hU hl) S E F (Traced r))
    (hf : ∀ᶠ n in atTop, ∀ j ∈ F n, ∀ z ∈ U,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed j)) (Narrow.Germ.lift z))

include h hf

theorem partial_visible {J : Finset PlaneSite} (hJ : J ⊆ Narrow.Germ.cells hU hl) :
    VisibleRatio (planeLaw ν) (law μ) planeMeas (sample r) (squareUnion a l J S) E F := by
  induction J using Finset.induction_on with
  | empty =>
    have hzero : squareUnion a l ∅ S = fun _ => ∅ := by
      funext n
      simp [squareUnion]
    rw [hzero]
    exact VisibleRatio.empty (positive_planeLaw ν)
  | @insert i J hi ih =>
    have hsub : J ⊆ Narrow.Germ.cells hU hl := (Finset.subset_insert i J).trans hJ
    have hii : i ∈ Narrow.Germ.cells hU hl := hJ (Finset.mem_insert_self i J)
    have hstep := h.cuts hU hl (Eventually.of_forall r.limit.1.1) hf hsub hii hi
    refine ((ih hsub).chain hstep.visible (positive_planeLaw ν)
      (fun n => (sample_law r n).measurable)).congr ?_
    exact .of_forall fun n => by
      simp only [squareUnion, Finset.biUnion_insert, Finset.union_comm]

theorem visible
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U) :
    VisibleRatio (planeLaw ν) (law μ) planeMeas (sample r) S E F :=
  (h.partial_visible hU hl hf (Finset.Subset.refl _)).congr
    (hs.mono fun _ hn => squareUnion_eq hU hl hn)

/-- A global field version with common upper and reciprocal bounds. -/
theorem field
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, a n • Sweep.position (1, 0) j ∈ U) :
    Nonempty (FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r) S E F) := by
  obtain ⟨C, hC, hb⟩ := bounded_of_region ν hU r.limit.1.2 (.of_forall r.limit.1.1) hl hs hf
  exact VisibleRatio.field (m := globalGerm) (X := Prod.fst) (h.visible hU hl hf hs) hC hb

end PieceTests
end Likelihood

end UniqueCFT.StripWindow
end
