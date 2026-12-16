module

public import UniqueCFT.Lattice.Report.Arc.CubeSymmetry

/-! Quotient parity for regular coefficient energies, requiring
symmetry only of their actual spin and spatial readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior.Solved

open QFTModel.Ising3D Null Radial Spatial
open scoped Classical TensorProduct

variable {A N H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {B : Base A} {n : ℕ} {w : Weight} {a : P.menu.A}
    {q : A ⊗[ℝ] Space P.menu.A} {D : Step P n w a}
    {U : Mode A (A ⊗[ℝ] ↥(localized P.menu.A)) N H} {Q : System B U}
    (h : Solved w a q (report B D q)) (ho : Odd n)
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = reverse w a q (report B D q))
    (hp : Resampling.RegularEnergy w a q)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

include h ho he hR hp

theorem quotient_spin_energy
    (hs : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q) :
    QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A) := by
  rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
  exact h.quotient_symmetry hp hs (report_spin B D q ho) he hR (tableSpin_twice P.menu.involutive)

theorem quotient_cube_energy (M : MenuAction Cube.action P.menu) (g : Cube)
    (hg : g*g = 1) (hq : (Cube.action.relabel M.act g).SymmetricRing w q) :
    QuotientSymmetry Q ((Cube.action.reading M.act g).baseChange A) := by
  rw [← Cube.action.relabel_reading M.act g]
  refine h.quotient_symmetry hp hq (report_spatial B D q ho M g) he hR ?_
  rw [Cube.action.relabel_reading M.act g]
  intro x
  apply Subtype.ext
  funext y
  rw [Action.reading_apply,Action.reading_apply,← Cube.action.transport_mul,hg,
    Cube.action.transport_one]

theorem quotient_negative_energy (M : MenuAction Cube.action P.menu)
    (hq : (Cube.action.relabel M.act Cube.negative).SymmetricRing w q) :
    QuotientSymmetry Q ((tableInvert (M.act Cube.negative)).baseChange A) := by
  rw [← Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
  refine h.quotient_symmetry hp hq (report_spatial B D q ho M Cube.negative) he hR ?_
  rw [Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
  exact tableInvert_twice (Cube.negative_involutive M.act)

end UniqueCFT.Report.Arc.Posterior.Solved
end
