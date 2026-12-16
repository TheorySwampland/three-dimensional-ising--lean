module

public import UniqueCFT.Lattice.Strip.Window.Record
public import UniqueCFT.Lattice.Strip.Window.Likelihood
public import UniqueCFT.Entropy.Transfer.Observation

/-! Five disjoint records of one finite observation. All marginal
identities below refer to the original probability law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

/-- The auxiliary sites, after removing both cores and both collars. -/
abbrev rest := (b.volume \ (p.first ∪ p.second)) \ (b.first ∪ b.second)

abbrev coord := recordPattern p.disjoint b.contain b.records

def label (x : PlaneSite → Bool) : b.Boundary × b.Rest :=
  ((readPattern b.first x, readPattern b.second x), readPattern b.rest x)

def core (p : Pair) (x : PlaneSite → Bool) : Pattern p.first × Pattern p.second :=
  (readPattern p.first x, readPattern p.second x)

theorem coord_read (x : PlaneSite → Bool) :
    b.coord (readPattern b.volume x) = (b.label x, core p x) := rfl

variable (ν : CriticalState)

abbrev distribution := spinTable (planeLaw ν) p.disjoint b.contain b.records

theorem distribution_read (x : PlaneSite → Bool) :
    b.distribution ν (b.label x) (core p x) = mass (planeLaw ν) b.volume x := by
  change weight (planeLaw ν) (b.coord.symm (b.label x, core p x)) = _
  rw [← b.coord_read x, Equiv.symm_apply_apply]
  rfl

theorem distribution_integral (f : b.Boundary × b.Rest → Pattern p.first × Pattern p.second → ℝ) :
    (∫ x, f (b.label x) (core p x) ∂(planeLaw ν).toMeasure) =
      ∑ w, ∑ z, b.distribution ν w z * f w z := by
  have h := integral_test (planeLaw ν) b.volume ∅
    (fun x _ => f (b.coord x).1 (b.coord x).2)
  simp only [pair, Entropy.cylinder_empty, Set.inter_univ, Fintype.sum_unique] at h
  refine h.trans ?_
  rw [← b.coord.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem two_integral (A B : Finset PlaneSite) (x : PlaneSite → Bool) :
    (∫ y, if readPattern A y = readPattern A x then
      (if readPattern B y = readPattern B x then (1 : ℝ) else 0) else 0
        ∂(planeLaw ν).toMeasure) = mass (planeLaw ν) (A ∪ B) x := by
  rw [integral_test (planeLaw ν) A B
    (fun a b => if a = readPattern A x then (if b = readPattern B x then 1 else 0) else 0),
    mass_union]
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']

end Buffer


end UniqueCFT.StripWindow
end
