module

public import UniqueCFT.Conformal.Pressure.Approximation.Graph
public import UniqueCFT.Conformal.Pressure.Orbit.Bounded
import Mathlib.Tactic.Positivity

/-! Two versions of common orbit density, with or without a uniform
bound on a commutant representative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

theorem common_closure (h : HST M Ω U A) {Z : H →L[ℂ] H} (hz : Z ∈ M.commutant)
    {P : ℝ → Prop} (hp : P (4*‖Z‖+1)) :
    Z Ω ∈ closure (testSet M Ω P) := by
  obtain ⟨z,hz',hk,hy,ht⟩ := bounded_common_orbit h.cyclic h.dual h.unit hz
  apply isClosed_closure.mem_of_tendsto ht
  refine .of_forall fun n => subset_closure ?_
  obtain ⟨y,hy',he⟩ := hy n
  refine ⟨⟨_,by positivity,hp,?_⟩, ‖y‖,norm_nonneg _,?_⟩
  · intro X hX
    exact (dominated_orbit Ω (hz' n) X hX).trans
      (mul_le_mul_of_nonneg_right (hk n) (norm_nonneg _))
  · rw [← he]
    exact dominated_orbit Ω (M := M.commutant)
      (by rwa [VonNeumannAlgebra.commutant_commutant])

theorem unrestricted_closure (h : HST M Ω U A) (x : H) :
    x ∈ closure (testSet M Ω (fun _ => True)) := by
  refine closure_minimal ?_ isClosed_closure (h.dual x)
  rintro _ ⟨Z,rfl⟩
  exact common_closure h Z.property trivial

end UniqueCFT.Entropy.Pressure.Approximation
end
