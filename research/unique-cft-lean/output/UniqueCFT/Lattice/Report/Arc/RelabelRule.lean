module

public import UniqueCFT.Lattice.Report.Arc.RelabelReport
public import UniqueCFT.Lattice.Report.Arc.RelabelSymmetry
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan

/-! Spin reversal and central inversion for the actual block
protocol. The same argument covers all elements of the spatial
group, including generators that are not themselves central. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior.Solved

open QFTModel.Ising3D Null Radial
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
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000

include h ho he hR hp

theorem quotient_spin : QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A) := by
  rw [← Relabel.spin_reading P.menu.flip P.menu.involutive]
  exact h.quotient_symmetry (Resampling.regularEnergy_of_span w a q hp)
    (spin_of_span q hp) (report_spin B D q ho) he hR (tableSpin_twice P.menu.involutive)

variable {G : Type} [Group G] [Fintype G] {E : Spatial.Action G}
    (M : Spatial.MenuAction E P.menu) (g : G)

theorem quotient_spatial (hq : (E.relabel M.act g).SymmetricRing w q) :
    (∀ z, (E.reading M.act g).baseChange A (Q.σ z) ∈ LinearMap.range Q.σ) ∧
      ∀ f, (E.reading M.act g).baseChange A (Q.R f) = Q.R ((E.reading M.act g).baseChange A f) := by
  rw [← E.relabel_reading M.act g]
  exact h.quotient_relabel (Resampling.regularEnergy_of_span w a q hp)
    hq (report_spatial B D q ho M g) he hR

theorem quotient_invert (hi : E.motion g = Spatial.inversion)
    (hi' : Function.Involutive (M.act g)) (hq : (E.relabel M.act g).SymmetricRing w q) :
    QuotientSymmetry Q ((tableInvert (M.act g)).baseChange A) := by
  rw [← E.relabel_inversion M.act g hi]
  refine h.quotient_symmetry (Resampling.regularEnergy_of_span w a q hp)
    hq (report_spatial B D q ho M g) he hR ?_
  rw [E.relabel_inversion M.act g hi]
  exact tableInvert_twice hi'

end UniqueCFT.Report.Arc.Posterior.Solved
end
