module

public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The graph records the strong derivative itself. In the convention
of the unitary group this is i times the self-adjoint generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E)

/-- The infinitesimal action of the geometric unitary group. -/
def generatorGraph : Submodule ℂ (E × E) where
  carrier := {w | HasDerivAt (fun t => U.U t w.1) w.2 0}
  zero_mem' := by
    change HasDerivAt (fun t => U.U t 0) 0 0
    simp only [map_zero]
    exact hasDerivAt_const 0 0
  add_mem' := by
    rintro ⟨x,y⟩ ⟨p,q⟩ (hx : HasDerivAt (fun t => U.U t x) y 0)
      (hp : HasDerivAt (fun t => U.U t p) q 0)
    change HasDerivAt (fun t => U.U t (x+p)) (y+q) 0
    simp only [map_add]
    exact hx.fun_add hp
  smul_mem' := by
    rintro c ⟨x,y⟩ (hx : HasDerivAt (fun t => U.U t x) y 0)
    change HasDerivAt (fun t => U.U t (c • x)) (c • y) 0
    simp only [map_smul]
    exact hx.const_smul c

theorem mem_generatorGraph (x y : E) :
    (x,y) ∈ generatorGraph U ↔ HasDerivAt (fun t => U.U t x) y 0 := Iff.rfl

theorem orbit_derivative_at {x y : E} (h : (x,y) ∈ generatorGraph U) (s : ℝ) :
    HasDerivAt (fun t => U.U t x) (U.U s y) s := by
  have hd := (mem_generatorGraph U x y).mp h
  have hx := mem_generatorDomain_of_hasDerivAt U hd
  rw [hd.unique (hasDerivAt_energy U hx), map_smul]
  exact hasDerivAt_energy_at U hx s

/-- Unitarity gives uniform convergence of the derivatives on all real times. -/
theorem closed_generatorGraph : IsClosed (generatorGraph U : Set (E × E)) := by
  refine IsSeqClosed.isClosed ?_
  intro w z hw ht
  have hu : TendstoUniformly (fun n t => U.U t (w n).2) (fun t => U.U t z.2) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ht.snd_nhds ε hε] with n hn
    intro t
    rw [dist_eq_norm, ← map_sub, norm_orbit, ← dist_eq_norm, dist_comm]
    exact hn
  have hd := hasDerivAt_of_tendstoUniformly (f := fun n t => U.U t (w n).1)
    (g := fun t => U.U t z.1) hu (Eventually.of_forall fun n => orbit_derivative_at U (hw n))
    (fun t => ((U.U t).continuous.tendsto _).comp ht.fst_nhds) 0
  rw [U.zero, one_apply_eq_self] at hd
  exact hd

end StressTensor.IsingIII.WardCharge.Observable.Local
end
