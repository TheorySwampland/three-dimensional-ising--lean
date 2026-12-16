module

public import UniqueCFT.Lattice.Report.Arc.RelabelRule
public import UniqueCFT.Lattice.Report.Spatial.CubeAxes

/-! The finite posterior on the deformed quotient respects the
generators of the cube. Squaring the corresponding group elements
also gives the involution requirement on the full reading space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Null Radial Spatial
open scoped Classical TensorProduct

namespace Spatial.Cube

theorem axis_square (i : Fin 3) : axisReflection i * axisReflection i = 1 := by
  apply Cube.ext
  · rfl
  · funext j
    exact Bool.xor_self (decide (j = i))

theorem exchange_square (i j : Fin 3) : exchange i j * exchange i j = 1 := by
  apply Cube.ext
  · apply Equiv.ext
    intro k
    exact Equiv.swap_apply_self _ _ _
  · rfl

theorem negative_square : negative * negative = 1 := by rfl

theorem negative_involutive {Y : Type} (φ : Cube →* Equiv.Perm Y) :
    Function.Involutive (φ negative) := by
  intro y
  rw [← Equiv.Perm.mul_apply,← map_mul,negative_square,map_one]
  rfl

end Spatial.Cube

namespace Arc.Posterior.Solved

variable {A N H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {B : Base A} {n : ℕ} {w : Weight} {a : P.menu.A}
    {q : A ⊗[ℝ] Space P.menu.A} {D : Step P n w a}
    {U : Mode A (A ⊗[ℝ] ↥(localized P.menu.A)) N H} {Q : System B U}
    (h : Solved w a q (report B D q)) (ho : Odd n)
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = reverse w a q (report B D q))
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

include h ho he hR hp

theorem quotient_cube (M : MenuAction Cube.action P.menu) (g : Cube)
    (hg : g*g = 1) (hq : (Cube.action.relabel M.act g).SymmetricRing w q) :
    QuotientSymmetry Q ((Cube.action.reading M.act g).baseChange A) := by
  obtain ⟨h₁,h₂⟩ := h.quotient_spatial ho he hR hp M g hq
  refine ⟨?_,h₁,fun x => by rw [h₂,sub_self]; exact Submodule.zero_mem _⟩
  have h₀ (x : localized P.menu.A) :
      Cube.action.reading M.act g (Cube.action.reading M.act g x) = x := by
    apply Subtype.ext
    funext y
    rw [Action.reading_apply,Action.reading_apply,← Cube.action.transport_mul,hg,
      Cube.action.transport_one]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a y => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,h₀]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem quotient_negative (M : MenuAction Cube.action P.menu)
    (hq : (Cube.action.relabel M.act Cube.negative).SymmetricRing w q) :
    QuotientSymmetry Q ((tableInvert (M.act Cube.negative)).baseChange A) :=
  h.quotient_invert ho he hR hp M Cube.negative Cube.motion_negative
    (Cube.negative_involutive M.act) hq

end Arc.Posterior.Solved
end UniqueCFT.Report
end
